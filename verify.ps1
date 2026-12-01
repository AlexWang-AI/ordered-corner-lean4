[CmdletBinding()]
param(
    [string]$PackagesDir = (Join-Path $PSScriptRoot '.lake/packages'),
    [string]$ScratchRoot = [IO.Path]::GetTempPath(),
    [string]$Report = (Join-Path $PSScriptRoot 'VERIFICATION.txt'),
    [string]$ContinueScratch
)

# Each run gets new sources, local olean output, and a read-only view of
# compiled external packages via LEAN_PATH. One checker thread bounds memory.
$ErrorActionPreference = 'Stop'
$PSNativeCommandUseErrorActionPreference = $false
$package = (Resolve-Path -LiteralPath $PSScriptRoot).Path
$cache = (Resolve-Path -LiteralPath $PackagesDir).Path
$Report = [IO.Path]::GetFullPath($Report)
$scratch = if ($ContinueScratch) { (Resolve-Path -LiteralPath $ContinueScratch).Path } else {
    Join-Path ([IO.Path]::GetFullPath($ScratchRoot)) ('ordered-corner-verify-' + [guid]::NewGuid().ToString('N'))
}
$out = Join-Path $scratch '.lake/build/lib/lean'
$log = Join-Path $scratch 'verification.log'
$started = [DateTime]::UtcNow
$watch = [Diagnostics.Stopwatch]::StartNew()
$prevSearch = $env:LEAN_PATH
$prevThreads = $env:LEAN_NUM_THREADS
$inputs = @('lean-toolchain', 'lakefile.toml', 'lake-manifest.json', 'CornerRemoval.lean', 'Audit.lean')
$inputs += @(Get-ChildItem -LiteralPath (Join-Path $package 'CornerRemoval') -File -Filter '*.lean' -Recurse |
    ForEach-Object { [IO.Path]::GetRelativePath($package, $_.FullName).Replace('\','/') } | Sort-Object)
$hashes = @{}
$changed = @{}
$prior = ''
$completedFrontEnd = $false
if ($ContinueScratch) {
    if ([IO.Path]::GetFileName($scratch) -notmatch '^ordered-corner-verify-[0-9a-f]{32}$') {
        throw 'A continuation must use a fresh workspace previously created by this verifier.'
    }
    $prior = [IO.File]::ReadAllText($log)
    if ($prior -notmatch 'Clean source compilation passed for \d+ modules\.' -or
        $prior -notmatch '(?s)> leanchecker -v CornerRemoval Audit\s+replaying .*?exit=0') {
        throw 'The initial isolated build and kernel replay must have succeeded before a source update can be applied.'
    }
    if ($prior.LastIndexOf('> lean -j1 -o ') -gt $prior.LastIndexOf('> leanchecker -v CornerRemoval Audit')) {
        if ($prior.LastIndexOf('Clean source compilation passed for ') -lt $prior.LastIndexOf('> lean -j1 -o ')) {
            throw 'An interrupted compiler pass is incomplete. Start a new isolated run.'
        }
        # A previous updated pass compiled its whole graph, e.g. if a later
        # audit parser stopped before launching the checker. Replay is still
        # mandatory on the final, frozen graph.
        $completedFrontEnd = $true
    }
}

function Record([string]$s) {
    [IO.File]::AppendAllText($log, $s + [Environment]::NewLine)
    Write-Host $s
}

function Checked([string]$exe, [string[]]$arguments) {
    $timer = [Diagnostics.Stopwatch]::StartNew()
    Record ('> ' + $exe + ' ' + ($arguments -join ' '))
    $lines = @(& $exe @arguments 2>&1 | ForEach-Object { "$_" })
    $result = $LASTEXITCODE
    foreach ($line in $lines) { Record $line }
    Record ('exit={0}  seconds={1:F2}' -f $result, $timer.Elapsed.TotalSeconds)
    if ($result -ne 0) { throw "$exe exited with $result. See $log" }
    return $lines
}

function PublishReport {
    $raw = [IO.File]::ReadAllText($log)
    $runs = [regex]::Matches($raw, '(?ms)^> (?<cmd>[^\r\n]+)\r?\n(?<output>.*?)(?<exit>^exit=(?<code>\d+)  seconds=(?<seconds>[\d.,]+))\r?$')
    $last = @{}
    foreach ($run in $runs) {
        if ($run.Groups['code'].Value -eq '0') { $last[$run.Groups['cmd'].Value] = $run }
    }
    $s = [Collections.Generic.List[string]]::new()
    $s.Add('Ordered binary corner: verified final source tree')
    $s.Add('All project artifacts were built in an initially empty workspace. Changes during the run invalidated affected modules and their dependents. The final kernel replay covered the whole graph.')
    $s.Add('Only the stock Lean toolchain and third-party olean caches from the locked packages were imported. All tracked external sources matched their recorded git revisions.')
    $s.Add(('Initial start UTC ' + ([regex]::Match($raw, '(?m)^Started \(UTC\) ([^\r\n]+)').Groups[1].Value)))
    $s.Add(([regex]::Matches($raw, '(?m)^PASS\.[^\r\n]+') | Select-Object -Last 1).Value)
    $s.Add('Compiler and Lake versions')
    $s.Add($last['lean --version'].Groups['output'].Value.TrimEnd())
    $s.Add($last['lake --version'].Groups['output'].Value.TrimEnd())
    $s.Add('Locked external packages')
    foreach ($d in $locked) { $s.Add($d.name + ' ' + $d.rev) }
    $s.Add('Final input SHA-256')
    foreach ($relative in $inputs) { $s.Add($hashes[$relative] + '  ' + $relative) }
    $s.Add((Get-FileHash -LiteralPath (Join-Path $package 'verify.ps1') -Algorithm SHA256).Hash + '  verify.ps1')
    $s.Add('Literal source scan (sorry, admit, native_decide, axiom): ' + $tokenHits.Count + ' file(s) with hits.')
    $s.Add('Final source compile of each module in the clean workspace; all exit 0 (seconds)')
    foreach ($name in ($modules.Keys | Sort-Object)) {
        $src = $modules[$name]
        $key = 'lean -j1 -o .lake/build/lib/lean/' + $src.Substring(0,$src.Length-5) + '.olean ' + $src
        $s.Add(($name + '  ' + $last[$key].Groups['seconds'].Value))
    }
    $s.Add('Elaborated statements and transitive axiom audit')
    $s.Add($last['lean -j1 -o .lake/build/lib/lean/Audit.olean Audit.lean'].Groups['output'].Value.TrimEnd())
    if ($last.ContainsKey('lean -j1 VerifySupplement.lean')) { $s.Add($last['lean -j1 VerifySupplement.lean'].Groups['output'].Value.TrimEnd()) }
    $s.Add('Allowed transitive axioms: propext, Classical.choice, Quot.sound. Checked ' + $expected.Count + ' distinct declarations.')
    $s.Add('Final kernel replay, LEAN_NUM_THREADS=1')
    $s.Add($last['leanchecker -v CornerRemoval Audit'].Value.TrimEnd())
    $s.Add('Full execution log SHA-256 ' + (Get-FileHash -LiteralPath $log -Algorithm SHA256).Hash)
    [IO.File]::WriteAllLines($Report, $s)
}

[void][IO.Directory]::CreateDirectory($out)
Write-Host "Clean source directory: $scratch"
foreach ($relative in $inputs) {
    $source = Join-Path $package $relative
    $target = Join-Path $scratch $relative
    [void][IO.Directory]::CreateDirectory([IO.Path]::GetDirectoryName($target))
    $sourceHash = (Get-FileHash -LiteralPath $source -Algorithm SHA256).Hash
    if ($ContinueScratch -and (Test-Path -LiteralPath $target)) {
        $oldHash = (Get-FileHash -LiteralPath $target -Algorithm SHA256).Hash
        if (-not $prior.Contains($oldHash + '  ' + $relative)) {
            throw "Unaccounted previous source for $relative. Start a new run."
        }
        if ($oldHash -ne $sourceHash) {
            if (-not $relative.EndsWith('.lean')) { throw "Build configuration changed. Start a new run." }
            $changed[$relative] = $true
        }
    } else { $changed[$relative] = $true }
    Copy-Item -LiteralPath $source -Destination $target -Force
    $hashes[$relative] = (Get-FileHash -LiteralPath $target -Algorithm SHA256).Hash
}

Push-Location -LiteralPath $scratch
try {
    if ($ContinueScratch) {
        Record 'Continuation of the isolated source build for additions or revisions during the previous pass.'
        Record ('New or changed sources ' + (($changed.Keys | Sort-Object) -join ', '))
    } else {
        Record 'Ordered binary corner: clean source build, declaration audit and kernel replay'
    }
    Record ('Started (UTC) ' + $started.ToString('o'))
    Record ('Fresh workspace ' + [IO.Path]::GetFileName($scratch))
    Record 'External input: third-party olean caches for packages in lake-manifest.json; the stock Lean toolchain supplies core libraries.'
    Record 'Project input: the listed source files. No prebuilt project artifacts copied into the fresh workspace.'
    Record 'Source manifest (SHA-256)'
    foreach ($relative in $inputs) { Record ($hashes[$relative] + '  ' + $relative) }
    Record 'Locked dependency commits'
    $locked = (Get-Content -LiteralPath 'lake-manifest.json' -Raw | ConvertFrom-Json).packages
    $libPaths = @($out)
    foreach ($d in $locked) {
        if ($d.type -ne 'git') { throw "Expected a git lock for $($d.name)." }
        $dir = Join-Path $cache $d.name
        $head = (& git -C $dir rev-parse HEAD | Out-String).Trim()
        if ($LASTEXITCODE -ne 0 -or $head -ne $d.rev) { throw "Dependency revision mismatch: $($d.name), expected $($d.rev), found $head." }
        $changes = (& git -C $dir status --porcelain --untracked-files=no | Out-String).Trim()
        if ($LASTEXITCODE -ne 0 -or $changes) { throw "Tracked third-party sources differ from their lock for $($d.name)." }
        $lib = Join-Path $dir '.lake/build/lib/lean'
        if (Test-Path -LiteralPath $lib) {
            $libPaths += $lib
            Record ($d.name + ' ' + $head + ' (library cache present)')
        } else {
            Record ($d.name + ' ' + $head + ' (no library cache on search path)')
        }
    }
    $env:LEAN_PATH = $libPaths -join [IO.Path]::PathSeparator
    $env:LEAN_NUM_THREADS = '1'
    $leanVersion = @(Checked 'lean' @('--version'))
    $pin = (Get-Content -LiteralPath 'lean-toolchain' -Raw).Trim()
    if ($pin -notmatch '^leanprover/lean4:v(\d+\.\d+\.\d+)$' -or ($leanVersion -join ' ') -notmatch ('version ' + [regex]::Escape($Matches[1]) + ',')) {
        throw "Toolchain mismatch for $pin."
    }
    [void](Checked 'lake' @('--version'))
    $modules = @{}
    $deps = @{}
    $completed = @{}
    foreach ($relative in $inputs) {
        if ($relative.EndsWith('.lean')) {
            $name = $relative.Substring(0, $relative.Length - 5).Replace('/', '.')
            $modules[$name] = $relative
        }
    }
    $tokenHits = @()
    foreach ($name in $modules.Keys) {
        $src = Get-Content -LiteralPath $modules[$name] -Raw
        if ($src -match '\b(sorry|admit|native_decide|axiom)\b') {
            $tokenHits += $modules[$name]
        }
        $matchesHere = [regex]::Matches($src, '(?m)^\s*(?:(?:public|private|meta)\s+)*import\s+(?<module>[A-Za-z_][\w.]*)')
        $deps[$name] = @($matchesHere | ForEach-Object { $_.Groups['module'].Value } | Where-Object { $modules.ContainsKey($_) })
    }
    Record ('Literal source scan (sorry, admit, native_decide, axiom). Files with hits: ' +
        $tokenHits.Count + ' ' + ($tokenHits -join ', '))
    if ($ContinueScratch) {
        $dirty = @{ Audit = $true }
        foreach ($name in $modules.Keys) {
            $olean = Join-Path $out ($modules[$name].Substring(0, $modules[$name].Length - 5) + '.olean')
            $hasCheck = $prior.Contains('replaying ' + $name + [Environment]::NewLine)
            if ($completedFrontEnd) {
                $command = '> lean -j1 -o .lake/build/lib/lean/' +
                    $modules[$name].Substring(0, $modules[$name].Length - 5) + '.olean ' + $modules[$name]
                $hasCheck = $hasCheck -or $prior.Contains($command + [Environment]::NewLine)
            }
            if ($changed.ContainsKey($modules[$name]) -or -not (Test-Path -LiteralPath $olean) -or -not $hasCheck) { $dirty[$name] = $true }
        }
        do {
            $before = $dirty.Count
            foreach ($name in $modules.Keys) {
                if (@($deps[$name] | Where-Object { $dirty.ContainsKey($_) }).Count -gt 0) { $dirty[$name] = $true }
            }
        } until ($before -eq $dirty.Count)
        foreach ($name in $modules.Keys) {
            if (-not $dirty.ContainsKey($name)) { $completed[$name] = $true }
        }
        Record ('Previously compiled unchanged modules retained within this clean workspace: ' + $completed.Count)
    }
    $auditText = ''
    while ($completed.Count -lt $modules.Count) {
        $ready = @($modules.Keys | Where-Object {
            -not $completed.ContainsKey($_) -and @($deps[$_] | Where-Object { -not $completed.ContainsKey($_) }).Count -eq 0
        } | Sort-Object)
        if ($ready.Count -eq 0) { throw 'Unresolved project import cycle.' }
        foreach ($name in $ready) {
            $src = $modules[$name]
            $olean = '.lake/build/lib/lean/' + $src.Substring(0, $src.Length - 5) + '.olean'
            [void][IO.Directory]::CreateDirectory([IO.Path]::GetDirectoryName((Join-Path $scratch $olean)))
            $lines = @(Checked 'lean' @('-j1', '-o', $olean, $src))
            if ($name -eq 'Audit') { $auditText = $lines -join [Environment]::NewLine }
            $completed[$name] = $true
        }
    }
    Record ('Clean source compilation passed for {0} modules.' -f $completed.Count)
    $expected = @([regex]::Matches((Get-Content -LiteralPath 'Audit.lean' -Raw), '(?m)^#print axioms\s+([\w.]+)') |
        ForEach-Object { $_.Groups[1].Value })
    $supplements = [ordered]@{
        'CornerRemoval.IdentityBlock' = @('CornerRemoval.Identity.compatible_chain_repair',
            'CornerRemoval.Identity.cross_block_compatibility', 'CornerRemoval.Identity.diagonal_distance_le_mixed')
        'CornerRemoval.IdentityThin' = @('CornerRemoval.Identity.thin_sorted_blocks')
        'CornerRemoval.IdentityMain' = @('CornerRemoval.Identity.ordered_identity_bound')
        'CornerRemoval.Literature' = @('CornerRemoval.Orbit.all_patterns_of_lupini')
    }
    $extraImports = @($supplements.Keys | Where-Object { $modules.ContainsKey($_) })
    if ($extraImports.Count -gt 0) {
        $extraChecks = @($extraImports | ForEach-Object { $supplements[$_] })
        $extraLines = @($extraImports | ForEach-Object { 'import ' + $_ })
        $extraLines += @($extraChecks | ForEach-Object { '#print axioms ' + $_ })
        [IO.File]::WriteAllLines((Join-Path $scratch 'VerifySupplement.lean'), [string[]]$extraLines)
        $extraOutput = @(Checked 'lean' @('-j1', 'VerifySupplement.lean'))
        $expected += $extraChecks
        $auditText += [Environment]::NewLine + ($extraOutput -join [Environment]::NewLine)
    }
    $expected = @($expected | Select-Object -Unique)
    if ($expected.Count -eq 0) { throw 'No public declarations were selected for the axiom audit.' }
    foreach ($name in $expected) {
        $pattern = "'" + [regex]::Escape($name) + "' depends on axioms:\s*\[([^\]]*)\]"
        $m = [regex]::Match($auditText, $pattern)
        if ($auditText -match ("'" + [regex]::Escape($name) + "' does not depend on any axioms")) { continue }
        if (-not $m.Success) { throw "Missing axiom report for $name." }
        $used = @($m.Groups[1].Value.Split(',') | ForEach-Object { $_.Trim() } | Where-Object { $_ })
        foreach ($a in $used) {
            if ($a -notin @('propext','Classical.choice','Quot.sound')) { throw "Unexpected axiom $a in $name." }
        }
    }
    Record ('Transitive axiom allowlist passed for {0} public declarations.' -f $expected.Count)
    Record 'Replay: Lean rechecks declarations in each local module against its imports. Third-party modules are imported from the locked cache.'
    $replay = @(Checked 'leanchecker' @('-v', 'CornerRemoval', 'Audit'))
    foreach ($name in $completed.Keys) {
        if (($replay -notcontains ('replaying ' + $name))) { throw "Missing kernel replay record for $name." }
    }
    foreach ($line in $replay) {
        if ($line -match '^replaying (\S+)$' -and -not $completed.ContainsKey($Matches[1])) {
            throw "Unexpected compiled module in the scratch workspace: $($Matches[1]). Start a new run."
        }
    }
    foreach ($relative in $inputs) {
        if ((Get-FileHash -LiteralPath (Join-Path $package $relative) -Algorithm SHA256).Hash -ne $hashes[$relative]) {
            throw "Source changed during clean verification: $relative. Rerun using the final sources."
        }
    }
    $liveCount = @(Get-ChildItem -LiteralPath (Join-Path $package 'CornerRemoval') -File -Filter '*.lean' -Recurse).Count + 2
    if ($liveCount -ne $completed.Count) { throw 'Additional source modules appeared during verification. Apply a continuation to verify them.' }
    Record ('PASS. Replayed {0} project modules. End UTC {1}. Wall time {2:F2} seconds.' -f $completed.Count, [DateTime]::UtcNow.ToString('o'), $watch.Elapsed.TotalSeconds)
    PublishReport
} finally {
    Pop-Location
    $env:LEAN_PATH = $prevSearch
    $env:LEAN_NUM_THREADS = $prevThreads
}
