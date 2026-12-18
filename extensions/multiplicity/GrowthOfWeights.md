# What multiplicities add to the count

Theorem C.1 uses $W_d=\sum_{t\in T_d}\varphi(t)b_d(t)$, where $b_d(t)$ is the largest number of copies of one cyclotomic block affordable in an ordered coprime split of $t$. Write $R_d=\sum_{t\in T_d}\varphi(t)$.

## Finite estimates in Lean

For $2h\le d$, every admissible split in dimension $h$ works with its first factor repeated twice in dimension $d$. This gives the left inequality below. In any maximizing split $t=mn$, the contribution to $W_d$ equals the product of $b_d(t)\varphi(m)$ and $\varphi(n)$. Their sum is at most $d$. Consequently

$$R_d+R_h\le W_d\le d^2|T_d|/4.$$

The two formal statements are extra_half and depth_cap in [DepthSize](DepthSize.lean). For $4n\le d$ and $n\ge1$, [quartic_gain](NearQuartic.lean) gives

$$n^4\le 2\cdot10^{18}(W_d-R_d)(1+\lfloor\log_2 n\rfloor).$$

The proof needs only finite sums. In particular it does not rely on a prime number theorem. The standalone estimates in [CubicGain](CubicGain.lean) and [DepthCompare](DepthCompare.lean) can give stronger constants at small dimensions. For comparisons with the two-sign correction, subtract $2(d-2)$ from $W_d-R_d$ before doubling.

## A stronger estimate conditional on the paper analysis

The [analytic calculation for distinct orders](../length/Asymptotic.md) uses [Ford, Corollary 2 and Theorem 3](https://annals.math.princeton.edu/wp-content/uploads/annals-v168-n2-p01.pdf#page=6). Its conclusions are $|T_d|\asymp d^2/D(d)$ and $R_d\asymp d^4/D(d)$, with $D(x)=(\log x)^{1-(1+\log\log2)/\log2}(\log\log x)^{3/2}$. Apply the finite comparison above with $h=\lfloor d/2\rfloor$. Since $D(h)\asymp D(d)$, we get

$$W_d-R_d\asymp W_d\asymp d^4/D(d).$$

Thus the new multiplicity contribution has the same order as the distinct-root contribution in this analysis. The linear correction for the two signs does not change this comparison. These asymptotic estimates are outside the formal development. The upper bound concerns the sum used by these tests. It provides no upper bound on the minimum side length of a common law.
