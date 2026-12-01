param([Parameter(Mandatory=$true)][string]$Module)
$ErrorActionPreference = 'Stop'
if ($Module -notmatch '^[A-Za-z][A-Za-z0-9_]*(\.[A-Za-z][A-Za-z0-9_]*)*$') {
    throw "Expected a Lean module name."
}
$repo = [IO.Path]::GetFullPath((Join-Path $PSScriptRoot '../..'))
$packages = Join-Path $repo '.lake/packages'
$output = Join-Path $PSScriptRoot '.lake/build/lib/lean'
$dependencies = Get-ChildItem -LiteralPath $packages -Directory | ForEach-Object {
    $candidate = Join-Path $_.FullName '.lake/build/lib/lean'
    if (Test-Path -LiteralPath $candidate) { $candidate }
}
$env:LEAN_PATH = (@($output) + @($dependencies)) -join [IO.Path]::PathSeparator
$relative = $Module.Replace('.', '/')
$target = Join-Path $output ($relative + '.olean')
[IO.Directory]::CreateDirectory([IO.Path]::GetDirectoryName($target)) | Out-Null
Push-Location -LiteralPath $PSScriptRoot
try {
    & lean -o $target ($relative + '.lean')
    exit $LASTEXITCODE
} finally {
    Pop-Location
}
