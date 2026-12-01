# Polynomial removal for the ordered identity

Let $I=\left(\begin{smallmatrix}1&0\\0&1\end{smallmatrix}\right)$. For a binary $n\times n$ matrix $M$, let $N$ count choices $i<j,\ c<d$ inducing $I$, and let $D$ be the fewest entries one must flip to eliminate all such choices. Put $\rho=N/n^4$ and $\delta=D/n^2$. The supplement gives

$$
                    \rho\ \ge\ (\delta/14)^{16},\qquad n\ge2.
$$

The row and column orders in both $N$ and $D$ are those of the input. Complementing every bit gives the same estimate for the anti-identity. [Main theorem](CornerRemoval/IdentityMain.lean) · [Pattern definitions](CornerRemoval/CornerOrbit.lean) · [Anti-identity bound](CornerRemoval.lean)

Martino Lupini established polynomial removal for this ordered identity in Theorem 5.5. His proof uses compatible repair of nested rows, a triangular marker construction and a removal theorem for a row-permutation-closed pair of $2\times3$ patterns. The argument here also repairs rows to nested supports while preserving column sums, as in his Lemma 3.2. It charges the repair to minority orientation counts and samples the repaired blocks to obtain the explicit estimate above. [Lupini, *Polynomial removal for the ordered two-by-two identity matrix*](https://doi.org/10.5281/zenodo.23618367)

## Editing the row blocks

Partition the rows into consecutive blocks of height at most $L$. For columns $c<d$ let $u_b,v_b$ count rows of block $b$ having entries $10,01$, respectively, on these columns. Set $w_b=\min(u_b,v_b)$ and $S_{cd}=\sum_b w_b$. If $N_{cd}$ is the number of original identities on these two columns, then

$$
 S_{cd}^2 \le L S_{cd}+2\sum_{b<b'}u_b v_{b'} \le L S_{cd}+2N_{cd}.
$$

Indeed $w_b^2\le Lw_b$, and each cross term $w_bw_{b'}$ is at most the indicated number of ordered choices of a $10$ row followed by a $01$ row. With $W=\sum_{c<d}S_{cd}$, summing $(S_{cd}-L)_+^2\le2N_{cd}$ and applying Cauchy–Schwarz gives $W\le n^2L+2n\sqrt N$. [Block counts](CornerRemoval/IdentityBlocks.lean)

For a single block of height $r$, order its columns by increasing one-count, breaking ties by position. For each pair, the number of rows with $10$ in this auxiliary order equals the minority count. Summed over rows, the number of binary word inversions is therefore $W_b=\sum_{c<d}w_b$. A word with $J$ inversions has a set of at most $2\sqrt J$ positions meeting every inversion. Fill those positions to obtain a word of zeros followed by ones. The resulting rows form an inclusion chain. If $e_b$ entries were changed, Cauchy–Schwarz gives $e_b^2\le4rW_b$. [Inversion cover](CornerRemoval/Inversions.lean) · [Column-weight ranking](CornerRemoval/IdentityWeights.lean) · [Threshold repair](CornerRemoval/IdentityThreshold.lean)

Rank these rows by increasing support size. In this ranking, reset each column to the final segment whose size is its original one-count. Its additional cost equals the absolute change in column sum during the first repair, hence is at most the first repair cost on that column. The final block repair costs at most $2e_b$. Its number of $10$ rows on any specified ordered pair of columns equals the positive part of the difference of their original sums, so neither orientation count increases. [Column-sum restoration](CornerRemoval/IdentityRestore.lean) · [Weighted chain repair](CornerRemoval/IdentityWeighted.lean)

Let $A$ display the repaired rows in increasing rank within each block, and let $e$ send each original row index to its display position. The first cost is $d_1=\operatorname{Ham}(M,A\circ e)$, where composition acts on rows. Summing the block costs by Cauchy–Schwarz gives $d_1^2\le16nW$. Rows in a block are nested, so all identities of $A$ use distinct blocks. Each cross-block count for fixed columns is a product of the two corresponding orientation counts. Both factors are bounded by their original values. Consequently $N_I(A)\le N$. [Block assembly](CornerRemoval/IdentityBlockGlue.lean) · [Sorted repair](CornerRemoval/IdentityBlockRepairs.lean)

## Sampling and restoring the original order

For each ordered pair of rows of $A$, choose a column set meeting every identity on that pair by the same word inversion cover. The sum $V$ of the cover sizes satisfies $V^2\le4n^2N$. In each block partition the ranked rows into consecutive groups of $g$, followed by a possibly empty shorter group. Choose one row uniformly and independently in each full group. Two distinct rows have joint selection probability at most $1/g^2$. Zero every column in a cover of two selected rows. Some choice zeros a set $Z$ of at most $V/g^2$ columns. [Column covers](CornerRemoval/IdentityProjection.lean) · [Finite sampling](CornerRemoval/SamplingClasses.lean)

Within a block, replace each row by the last sampled row at or before its position, using zeros before the first sample. Each column is a threshold word there, so it changes in at most one gap of at most $2(g-1)$ unsampled rows. On the surviving columns, every cross-block identity would lift to two sampled rows, whose cover meets its columns. The output $H$ is free and remains nested within every block. For $k=\lfloor n/L\rfloor+1$ block labels, the second cost satisfies $d_2=\operatorname{Ham}(A,H)\le n(|Z|+2k(g-1))$. [Sampling repair](CornerRemoval/IdentityThin.lean)

Return $H\circ e$ to the original row positions. Rows in the same block remain comparable by inclusion in either order. Rows in distinct blocks retain their relative order. Thus $H\circ e$ is free and $\operatorname{Ham}(A\circ e,H\circ e)=d_2$, giving $D\le d_1+d_2$. [Pullback of costs and freeness](CornerRemoval/IdentityProjection.lean)

## Constants

For $N=0$ the input is free. Otherwise take $x=(N/n^4)^{1/16}$, $L=\lceil nx^2\rceil$, and $g=\lceil nx^3\rceil$. Then $0<x\le1$ and $nx^4=N^{1/4}\ge1$. In particular $L\le2nx^2$, $kx^2\le2$, and $g-1\le nx^3$. Substitution yields

$$
 W\le4x^2n^3,\qquad d_1\le8xn^2,\qquad
 |Z|\le2nx^2,\qquad 2k(g-1)\le4nx .
$$

Hence $d_2\le6xn^2$ and $\delta\le14x$. Raising this last inequality after dividing by $14$ gives the bound. [Rounding and arithmetic](CornerRemoval/IdentityScale.lean)
