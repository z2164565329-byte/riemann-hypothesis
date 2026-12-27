# 厄尔多斯第 855 题的部分结果 · A single logarithm for Erdős 855

**从 1 开始数，和从一个很大的整数开始数，连续数同样多的整数，哪一段里的素数更多？**

1923 年，Hardy 和 Littlewood 猜想，对所有整数 $x,y\ge 2$，从 1 到 $y$ 的素数至少和从 $x+1$ 到 $x+y$ 的一样多。我们证明，在下述范围内，第一段的素数**严格更多**，并给出差值下界。更短的区间仍未覆盖。

[定理原文](Erdos855.lean#L66-L89) · [和论文的门槛比较](Erdos855.lean#L30-L41) · [证明思路](#proof) · [复核命令](#reproduce)

设 $\pi(t)$ 是不超过 $t$ 的素数个数，$\log$ 是自然对数。取充分大的整数 $x$，比较 $1$ 到 $y$ 和 $x+1$ 到 $x+y$ 这两段。如果 $\frac{3}{2}\sqrt{x}\log x\le y\le x$，那么

$$
\pi(y)-\big(\pi(x+y)-\pi(x)\big)\ \ge\ \frac{y}{40\log y\log x}>0.
$$

[Chahal、Elma、Fellini、Vatwani、Vo 的论文](https://doi.org/10.4064/aa250808-4-11)于 2026 年刊登在 *Acta Arithmetica*。下表对照[预印本](https://arxiv.org/pdf/2503.02766)的两条推论。比较时两边都可以假设黎曼猜想。

| 比较项 | 论文中的界 | 本分支的界 |
| --- | --- | --- |
| 区间长度 $y$ 的下限 | $\frac{2+\varepsilon}{8\pi}\sqrt{x}\log^2 x$ | $\frac{3}{2}\sqrt{x}\log x$ |
| 两段素数个数 | 第一段至少一样多 | 第一段严格更多，有上面的差值下界 |
| 例外对数的上界 | $O(X^{3/2}\log^2 X)$ | $O(X^{3/2}\log X)$，将素数个数相等的情形也计入 |

对每个固定的倍数 $M>0$，只要 $x$ 足够大，新门槛乘以 $M$ 仍不超过表中原门槛。这个比较也已用 Lean 证明。结论没有给出实际可用的起点 $x_0$。

本分支由 [z2164565329-byte](https://github.com/z2164565329-byte) 借助 OpenAI Codex 完成。最终定理调用社区已有的黎曼猜想证明。这里公开的是第 855 题的部分结果，尚未经过期刊同行评议。

## Statements

Write $L=\log x$. For all sufficiently large integers $x$ and all integers
$\frac{3}{2}\sqrt{x}L\le y\le x$, the defect $\pi(x)+\pi(y)-\pi(x+y)$ is at least
$y/(40 L\log y)$. The same bound holds for
[real arguments with natural floors](HardyLittlewood.lean#L126-L147).

For all sufficiently large $X$, the number of pairs of integers
$2\le y\le x\le X$ with $\pi(x)+\pi(y)\le\pi(x+y)$, including ties, is at most
$\frac{3}{2} X^{3/2}\log X$. At each large $x$ every such $y$ lies below the
single-log threshold. Once $X$ is large, the finitely many small rows also fit
[inside the same rectangle](Exceptions.lean#L38-L80).

The two RH variants in [Google DeepMind's Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/624d63efb4e81505fe1eb8615bb4e1da46daa367/FormalConjectures/ErdosProblems/855.lean)
are proved [with their original statements](Erdos855.lean#L43-L64).
These are Corollaries 1.2 and 1.5 of
[B. Chahal, E. Elma, N. Fellini, A. Vatwani and D. N. T. Vo](https://arxiv.org/abs/2503.02766),
*Acta Arithmetica* 223 (2026), 185–196. The comparison here is specifically
with those bounds. The full eventual conjecture [Erdős 855](https://www.erdosproblems.com/855)
would require control with no such lower bound relating $y$ to $x$.

## Proof

**1. Majorize the entire interval.** Let $\Lambda$ denote the von Mangoldt
function, $\psi(t)=\sum_{n\le t}\Lambda(n)$, and put

$$
S(t)=\sum_{n\ge 1}\Lambda(n)\max(t/n-1,0),\qquad
B_r(t)=S(tr)-rS(t).
$$

For $r>1$, dividing $B_r(t)$ by $r-1$ counts all the weight up to $t$
and at most all the weight up to $tr$. Put $d=y/(Dx)$, $r=1+d$,
$z=x/r$, $s=r(1+y/x)$. Then $zr=x$ and $zs=x+y$. The
[trapezoid](Trapezoid.lean#L167-L205) $B_r(zs)-B_r(z)$ majorizes
$d(\psi(x+y)-\psi(x))$. Its main term is $zr(s-1)\log r$.

**2. Pay for the two edges together.** Let $Z(t)$ be the sum over nontrivial
zeta zeros of $t^\rho/(\rho(1-\rho))$, with multiplicities, and put
$M(r)=(r+1)\Re Z(1)-2\Re Z(r)$. On the critical line,
$|r^\rho-r|=\sqrt r\,|r^\rho-1|$ and $\rho(1-\rho)=|\rho|^2$. The factor
$(r^\rho-r)(s^\rho-1)$ in the mixed difference permits the comparison
$ab\le a^2+b^2/4$ at each zero. The [absolute cost](Trapezoid.lean#L46-L134)
is bounded by

$$
\sqrt x\,\big(M(r)+M(s)/4\big).
$$

This avoids two global estimates for $\psi$ and needs no truncation height.
Apply the first Riesz formula at $1$ and $r$, keeping $S(r)\ge0$.
For $1<r\le4$ and $(r-1)\sqrt x\ge 2^{15}$ this gives
[$M(r)\le(r-1)L/2$](UpperInterval.lean#L32-L64). The gamma correction
costs at most one in the mixed difference. Thus for $x\ge6$, $0<y\le x$,
$D\ge1$ and $2^{15}D\sqrt{x}\le y$ we obtain
[the following uniform bound](UpperInterval.lean#L152-L207).

$$
\psi(x+y)-\psi(x)\le y+\frac{1+y/x}{D}y+
\left(\frac{5+D+y/x}{8}L+1\right)\sqrt{x}.
$$

**3. Choose the smoothing width.** In the range $y\le x^{0.501}$ use $D=7/2$.
The right hand side is at most $1.995y$ for sufficiently large $x$, and
$1.995\log y\le L$. For $y\ge x^{0.501}$ use $D=L^2$. Here
$40\sqrt{x}L^4\le y$ eventually, and the same upper bound becomes at most
$y+y/(10L)$. See [the two estimates and the split](HardyLittlewood.lean#L29-L90).

**4. Keep a positive lower-order term.** On the long side of the split,
the estimate $\pi(y)\log y\ge y$ alone would be insufficient. The fixed-modulus
PNT implies $\theta(y)\ge y-y/(100\log y)$ eventually. Accounting for the
lower logarithmic weight of primes up to $y/2$ yields
[$\pi(y)\log y\ge y+y/(8\log y)$](PrimeLower.lean#L41-L99).
Every prime counted in the moving interval costs at least $L$ in $\psi$.
[Combining the inequalities](HardyLittlewood.lean#L94-L147) leaves the
claimed margin in both ranges.

## Reproduce

Use the pinned Lean toolchain and Python 3. Run at the repository root in a
POSIX shell with a fresh sibling directory for the additional Tau Ceti source.

```sh
git init ../TauCeti-source
git -C ../TauCeti-source fetch --depth=1 https://github.com/TauCetiProject/TauCeti.git 0866f4ca4376c22740f60d03a65c2e3929b4d4f4
git -C ../TauCeti-source checkout --detach FETCH_HEAD
lake exe cache get
lake build Main TauCeti.NumberTheory.Chebyshev.PrimeNumberTheorem $(python3 -c 'import json; print(" ".join(json.load(open("cramer-deps.json"))["dependencies"]))')
lake env python3 build_erdos855.py ../TauCeti-source
```

[The build script](build_erdos855.py) reuses the [Cramér source and digest checks](VERIFY-CRAMER.md#reproduce).
It compiles [PrimeWindow](PrimeWindow.lean) and the six modules above.
[Verify855.lean](Verify855.lean) inspects fourteen results, allowing only
`propext`, `Classical.choice` and `Quot.sound`. The last four theorems in
[Erdos855.lean](Erdos855.lean#L66-L89) use the [community proof of RH](https://github.com/leanprover-community/riemann-hypothesis/blob/cd181234705059a5719c24808d66945e79a23cab/src/Main.lean)
by Levent Alpöge with Claude. No changes were made to `src/` or the dependency pins.
The conditional theorems can also be read independently of this final application.

The six new modules contributed 57 distinct declarations, including 53 theorems,
in a local kernel replay. They build on [the explicit prime window](VERIFY-PREFIX.md)
and the work submitted to Tau Ceti in [#72844](https://github.com/TauCetiProject/TauCeti/pull/72844)
and [#72915](https://github.com/TauCetiProject/TauCeti/pull/72915).
This is an independent application in a personal fork. It does not claim a first
proof of RH or a solution of the unrestricted conjecture.
