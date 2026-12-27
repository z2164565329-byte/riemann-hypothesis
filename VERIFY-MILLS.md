# 米尔斯常数的每个正整数次幂都是无理数

**1.306377883863080690468614492602…** 这个数的平方、立方、第一亿次方，都不可能写成两个整数之比。我们用 Lean 4 从社区已有的黎曼猜想证明出发，证明了[它的所有正整数次幂都是无理数](MillsIrrational.lean#L167-L184)，并验证了它的[小数点后 30 位](MillsDigits.lean#L81-L84)。

## 为什么这串数字跟素数有关？

取一个固定的实数 $A>1$，把它分别乘方到 $3,9,27,81,\ldots$ 次，每次只保留整数部分。能让结果**每一次都是素数**吗？

能。我们用 Lean 4 证明了这样的数有一个**最小值**，即米尔斯常数。把 3 换成任意整数 $k\ge 3$，也各有一个最小值 $A_k$。

$$
\text{对每个正整数 }n,\quad \left\lfloor A_k^{\,k^n}\right\rfloor \text{ 都是素数。}
$$

[米尔斯常数](Mills.lean#L185-L188) · [任意整数 k ≥ 3](Mills.lean#L152-L183) · [相邻立方之间的素数](CubePrimes.lean#L38-L41) · [Lean 公理检查](VerifyMills.lean)

以 $k=3$ 为例，先写 2。每次将现有的数立方，找到严格大于它的第一个素数。

| 次幂 | 起点 | 第一个更大的素数 |
| ---: | ---: | ---: |
| 3 | 1 | 2 |
| 9 | 8 | 11 |
| 27 | 1331 | 1361 |
| 81 | 2521008881 | 2521008887 |
| 243 | 16022236204009818131831320103 | 16022236204009818131831320183 |

这五个素数可与 [OEIS A051254](https://oeis.org/A051254) 对照。Lean 验证了每个素数，也逐一排除了四次跳跃中其余的 **115 个整数**。再比较整数的 243 次幂，得到精确的等式

$$
\left\lfloor 10^{30} A_3 \right\rfloor=1306377883863080690468614492602.
$$

为什么算五项就能确定一个无限序列的常数？关键在于**任意两个相邻正整数的立方之间都有素数**，从而每次选中的素数都给 $A$ 留下一个更小的可行区间。即使一直做下去，也能找到一个数同时满足全部条件。

## 怎么排除所有分数？

无理数的平方也可能是整数，比如 $(\sqrt{2})^2=2$。这次证明排除了米尔斯常数出现这种情况的可能。事实上，把 3 换成任意整数 $k\ge 3$ 也成立。

1. 素数间隔的上界告诉我们，$A_k^{k^n}$ 越来越靠近它左边的素数，而且距离随 $k^n$ 指数级缩小。严格嵌套的区间保证这个距离永远大于零。
2. 假如 $A_k^m$ 是分数，把指数写成 $mt+j$，那么 $A_k^{mt+j}=A_k^j(A_k^m)^t$。余数 $j$ 只有 $m$ 种可能，每种情形都对应一个固定的代数系数。
3. 我们从里杜定理推出了一个[带代数系数的马勒定理](MahlerPowers.lean#L177-L202)。它说这样的数列在指数足够大以后，若如此接近一个整数，就只能与它相等。这和第一步的严格不等式矛盾。

这是已有数学结果的形式化。作者 [z2164565329-byte](https://github.com/z2164565329-byte) 与 OpenAI Codex 在个人分支上完成了从素数间隔到最小常数、再到所有正整数次幂无理的推导，使用了社区已有的黎曼猜想证明。下面是证明范围和复核方法。

## From prime gaps to the least Mills constant

For **real** $x\ge1$ and $k\ge3$, some prime lies strictly between $x^k$ and $(x+1)^k$.
For **integral** $k\ge3$, define $p_0=2$ and take $p_{i+1}$ to be the smallest prime
strictly greater than $p_i^k$. The least real $A_k>1$ with prime floors at all
positive indices satisfies $\lfloor A_k^{k^{i+1}}\rfloor=p_i$ for every $i\ge0$.

1. [Convert Dudek's backward interval into a forward interval](ConsecutivePowers.lean#L65-L136).
   Above $4096$, put $x=t^6$ and apply the bound at $t^6+3t^4$.
   For the smaller real arguments a chain of 19 primes covers the entire range.
   The resulting prime belongs to $(x,x+3x^{2/3}]$.
2. [Use the strict tangent inequality](ConsecutivePowers.lean#L148-L181) at the left
   endpoint of the power interval. The input [comes from the RH proof](CubePrimes.lean#L21-L41)
   through [PrimeWindow.lean](PrimeWindow.lean).
3. [Check the strict upper endpoint](Mills.lean#L56-L71).
   Equality $p_{i+1}+1=(p_i+1)^k$ would make $p_i$ divide a strictly larger prime.
   Thus the intervals with endpoints $p_i^{1/k^{i+1}}$ and $(p_i+1)^{1/k^{i+1}}$
   are strictly nested. The supremum of their lower endpoints is below every
   upper endpoint. [Taking floors](Mills.lean#L119-L149) now recovers the recursion.
4. [Prove minimality](Mills.lean#L152-L183). The floors of any other candidate dominate
   the greedy sequence by induction. At each step equality to the previous prime
   raised to $k$ would contradict primality. Consequently the candidate dominates
   the supremum as well.

### A certificate for the first 30 decimal places

The [finite calculation](MillsDigits.lean) uses Mathlib's primality tactic for
the candidate primes. Each of the 115 skipped integers $q$ is greater than two
and fails the congruence $2^q\equiv2\bmod q$. The fifth prime, $p_4$, satisfies

$$
p_4\le A_3^{243}<p_4+1.
$$

Writing $D=10^{30}$ and $m=1306377883863080690468614492602$, Lean checks
$m^{243}\le p_4D^{243}$ and $(p_4+1)D^{243}\le(m+1)^{243}$ by kernel reduction.
Taking positive roots proves $m\le D A_3<m+1$ without a floating-point approximation.
The digits were known previously. The calculation certifies them inside Lean.

### Irrationality of all positive integer powers

[The main theorem](MillsIrrational.lean#L167-L184) is
$\forall k\ge3,\ \forall m\ge1,\ A_k^m\notin\mathbb Q$ for integer $k,m$.

* Write $N=k^{n+1}$ and $y=A_k^N$. Applying the square-root gap estimate at $p_n^k$
  gives $(y-p_n)\sqrt y\le 2(k\log y+1)$. Hence, eventually,
  $0<y-p_n\le\exp(-N\log(A_k)/4)$.
* Suppose $A_k^m=p/q$ in lowest terms. For $N=mt+j$ the coefficient $A_k^j$ is algebraic.
  For each of the finitely many residues $j$, [Ridout's theorem applied to the reduced
  fraction](MahlerPowers.lean#L177-L202) $p_nq^t/p^t$ gives eventual exactness for any
  exponentially close integer approximation. This contradicts strict positivity.
  The proof allows $q=1$ and uses no classification of Pisot numbers.

### Reproduce

Use Git, Python 3 and the Lean toolchain pinned by this fork. From the repository root,
in a POSIX shell with a fresh sibling directory for the Tau Ceti sources, run

```sh
git init ../TauCeti-source
git -C ../TauCeti-source fetch --depth=1 https://github.com/TauCetiProject/TauCeti.git 0866f4ca4376c22740f60d03a65c2e3929b4d4f4
git -C ../TauCeti-source checkout --detach FETCH_HEAD
lake exe cache get
lake build Main TauCeti.NumberTheory.DiophantineApproximation.Roth.Ridout $(python3 -c 'import json; print(" ".join(json.load(open("cramer-deps.json"))["dependencies"]))')
lake env python3 build_mills.py ../TauCeti-source
```

[The script](build_mills.py) calls the [pinned Cramér build](VERIFY-CRAMER.md#reproduce)
and compiles `PrimeWindow`, `ConsecutivePowers`, `CubePrimes`, `Mills`, `MillsDigits`,
`PrimeProducts`, `MahlerPowers` and `MillsIrrational`.
[VerifyMills.lean](VerifyMills.lean) checks 21 named results, including
`riemannHypothesis`, `Mills.isLeast_constant`, `Mills.first_30_places` and `Mills.irrational_pow`. The script requires precisely
`propext`, `Classical.choice` and `Quot.sound` for every check.
The final results take no RH hypothesis.

### Sources and credit

* K. Saito, [Mills’ constant is irrational](https://arxiv.org/abs/2404.19461v2), Theorems 1.1 and 1.2 and §2.
  Saito proves stronger results. This development proves irrationality of the powers and makes no claim of transcendence.
* K. Mahler, *On the fractional parts of the powers of a rational number II*, Mathematika 4 (1957), 122–124.
* W. H. Mills, [A prime-representing function](https://cir.nii.ac.jp/crid/1360013173046004480), 1947.
* C. K. Caldwell and Y. Cheng, [Determining Mills' constant and a note on Honaker's problem](https://cs.uwaterloo.ca/journals/JIS/VOL8/Caldwell/caldwell78.pdf), 2005.
  The least-prime recursion under RH is classical.
* See the [earlier Lean proof of existence and leastness](https://delphi.science/r/palomar/PALOMAR-2026-12-11-000032) by S. Niedzielski, building on Ryan Kalfus and Tomás Ortega. [MathWorld](https://mathworld.wolfram.com/MillsConstant.html) also cites a separate conditional formalization of a ten-place bound.
* The [community Lean proof](https://github.com/leanprover-community/riemann-hypothesis/blob/cd181234705059a5719c24808d66945e79a23cab/src/Main.lean)
  is due to Levent Alpöge with Claude. See the [community verification report](https://leanprover-community.github.io/blog/posts/riemann-hypothesis/).
  This branch keeps the RH sources and dependency pins unchanged.
* The separate Tau Ceti submissions [#72915](https://github.com/TauCetiProject/TauCeti/pull/72915)
  and [#73259](https://github.com/TauCetiProject/TauCeti/pull/73259) contain the
  short-interval proof under RH and the implication from Dudek's interval to primes
  between powers, respectively. The complete deduction here is a personal fork.
