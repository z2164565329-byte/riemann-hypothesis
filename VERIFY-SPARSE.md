# 厄尔多斯第 855 题 · 例外数的近线性上界

**同样长的两段整数，从 1 开始的那段，素数会更多吗？**

Hardy 和 Littlewood 在 1923 年提出了这个问题的一个经典猜想。对整数 $2\le y\le x\le X$，第一段从 $1$ 数到 $y$，第二段从 $x+1$ 数到 $x+y$。我们把第二段素数**至少一样多**的数对全算进去。结果是

$$
\#\{(x,y):2\le y\le x\le X,\ \pi(x)+\pi(y)\le\pi(x+y)\}
= O\!\left(X\log^3 X\right).
$$

这里 $\pi(t)$ 是不超过 $t$ 的素数个数，对数取自然底。原猜想允许两段打平，真正的反例只占上面集合的一部分。我们没有证明反例不存在。

[Lean 定理原文](Erdos855Sparse.lean#L27-L47) · [证明思路](#proof) · [复核方法](#reproduce) · [作者的 GitHub](https://github.com/z2164565329-byte)

| 对比 | 计入的情况 | 数量上界 |
| --- | --- | --- |
| [Chahal 等，推论 1.5](https://arxiv.org/pdf/2503.02766#page=4) 中的 RH 结论 | 第二段更多 | $O(X^{3/2}\log^2 X)$ |
| [本项目上一版](VERIFY-855.md) | 第二段更多或打平 | $O(X^{3/2}\log X)$ |
| [本次证明](SparsePairs.lean#L166-L197) | 第二段更多或打平 | $O(X\log^3 X)$ |

论文上界与本次上界的增长量级之比为 $\sqrt X/\log X$，随 $X$ 增大趋于无穷。这是渐近上界的比较，不能据此断言某个具体范围里反例减少了多少。我们没有给出可直接用于计算的起始值和常数。

本分支由 [z2164565329-byte](https://github.com/z2164565329-byte) 和 OpenAI Codex 完成，使用了 Lean 社区已有的黎曼猜想证明。结果尚未经过期刊同行评议。这里只与指定论文比较，不主张首创。

## A near-linear exceptional set for the second Hardy–Littlewood conjecture

For positive integers $X$, count pairs $2\le y\le x\le X$ for which the interval
$(x,x+y]$ has at least as many primes as $(0,y]$. We obtain $O(X\log^3 X)$.
The [last statement](Erdos855Sparse.lean#L42-L47) spells out the whole set in Lean.
[The strict violations](Erdos855Sparse.lean#L34-L39) satisfy the same bound.

This improves the order in the RH part of Corollary 1.5 of
[B. Chahal, E. Elma, N. Fellini, A. Vatwani and D. N. T. Vo](https://doi.org/10.4064/aa250808-4-11),
*Acta Arithmetica* 223 (2026), 185–196, [preprint p. 4](https://arxiv.org/pdf/2503.02766#page=4).
It does not settle [Erdős problem 855](https://www.erdosproblems.com/855).
The statements with RH as an explicit hypothesis are in [SparsePairs](SparsePairs.lean#L166-L197).
The final applications in [Erdos855Sparse](Erdos855Sparse.lean) use the
[Lean community edition](https://github.com/leanprover-community/riemann-hypothesis/blob/cd181234705059a5719c24808d66945e79a23cab/src/Main.lean)
of Levent Alpöge's proof with Claude.

## Proof

**1. An excess of prime powers.** Write $\psi(t)=\sum_{n\le t}\Lambda(n)$.
The [single-log result](VERIFY-855.md) implies that a counted pair with both
coordinates large satisfies $y\le x^{0.501}$. Consequently

$$
\psi(x+y)-\psi(x)\ \ge\ \pi(y)\log x\ \ge\ 1.9 y.
$$

The [cutoff lemma](SparsePairs.lean#L66-L106) uses $\pi(y)\log y\ge y$ for
large $y$. The omitted bounded strip contains $O(X)$ pairs. Split the rest
into bands $5dx\le y\le 6dx$, with $d=(5/6)^j/100$.
There are [at most logarithmically many bands](SparsePairs.lean#L32-L64).

**2. Transfer an excess to the zeros.** Put $r=1+d$, $s=1+8d$,
$T=1/(8d)$, and apply the operator

$$
\Delta F(z) = F(zsr)-rF(zs)-F(zr)+rF(z)
$$

to the first Riesz sum of $\Lambda$. Each $z$ in $[(x-1)/r,x/r]$ has
$(x,x+y]\subseteq(zr,zs]$. The weight on this plateau is $d$, so the sum
is at least $9.5 d^2 z$. Its main term is $zr(s-1)\log r\le 8.5 d^2 z$.
The [gamma contribution](ShortAnomaly.lean#L28-L76) is at most
$6/z^2\le d^2z/2$. Thus the contribution of zeta zeros has absolute
value at least $d^2z/2$. [The same lemma](ShortAnomaly.lean#L117-L131)
also detects a deficit over the whole support of the trapezoid.

**3. Keep the cancellation among zeros.** On RH divide the zero contribution
by $\sqrt z$. It is then a sum of $c_\rho z^{i\gamma}$, where
$\rho=1/2+i\gamma$, with multiplicities $m_\rho$ included in

$$
c_\rho=\frac{m_\rho(r^\rho-r)(s^\rho-1)}{\rho(1-\rho)},\qquad
|c_\rho|\le\frac{32m_\rho}{(T+|\gamma|)^2}.
$$

For any finite truncation $P$ the [triangle kernel](MellinKernel.lean#L50-L83) gives

$$
\left|\int_0^L (L-z)z^{it}\,dz\right|
=\left|\frac{L^{2+it}}{(1+it)(2+it)}\right|
\le \frac{L^2}{1+t^2}.
$$

The sum of absolute coefficients is $O((1+\log T)/T)$. In every unit band
it is $O((1+\log T)/T^2)$, uniformly in the center. By
[summing the Cauchy weight](PoissonBands.lean#L70-L170) against this local bound,
then using the total mass for the other index, we get

$$
\int_0^{2X}(2X-z)|P(z)|^2\,dz
\ll X^2 \frac{(1+\log T)^2}{T^3}.
$$

No separation of ordinates is assumed. Absolute convergence and $|z^{i\gamma}|=1$
give [one finite truncation](RieszSpectrum.lean#L153-L175) with uniform error
at most $d^2/4$ for all $z>0$. This avoids interchanging an infinite double sum
and an integral.

**4. Count intervals.** Normalize the last integrand by $16/(Xd^4)$ to obtain
[a nonnegative majorant](ShortMeanSquare.lean#L55-L98) with integral
$O((X/d)(1+\log T)^2)$ on $[0,X]$. On the entire detected segment its
value is at least $z\ge x/2$. The segments for different integers $x$ have
disjoint interiors and length $1/r\ge 1/2$. For each $x$ there are at most
$6dx$ eligible integers $y$. The factor $d$ therefore cancels the inverse
width in the integral. Each [nonempty band](AnomalyCount.lean#L145-L166)
has $T\le X$ and contributes $O(X(1+\log X)^2)$ pairs. Summing the bands
proves the result.

## Reproduce

Use the pinned Lean toolchain and Python 3. Run at the repository root in a
POSIX shell with a fresh sibling directory for the additional Tau Ceti source.

```sh
git init ../TauCeti-source
git -C ../TauCeti-source fetch --depth=1 https://github.com/TauCetiProject/TauCeti.git 0866f4ca4376c22740f60d03a65c2e3929b4d4f4
git -C ../TauCeti-source checkout --detach FETCH_HEAD
lake exe cache get
lake build Main TauCeti.NumberTheory.Chebyshev.PrimeNumberTheorem $(python3 -c 'import json; print(" ".join(json.load(open("cramer-deps.json"))["dependencies"]))')
lake env python3 build_sparse.py ../TauCeti-source
```

[The script](build_sparse.py) checks the pinned Tau Ceti sources with the
[existing Cramér build](VERIFY-CRAMER.md#reproduce), then compiles the previous
[prime window](VERIFY-PREFIX.md), [single-log estimate](VERIFY-855.md) and eight
new modules. [VerifySparse.lean](VerifySparse.lean) checks fourteen declarations,
including the proof of RH. The allowed axioms are `propext`, `Classical.choice`
and `Quot.sound`. A local kernel replay of the eight new modules checked 116
declarations, including 105 theorems. No change to the community's source tree
or dependency pins is required.
