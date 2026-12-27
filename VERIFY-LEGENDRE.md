# 勒让德猜想 · 相邻平方数之间的例外有多少？

**在前 $X$ 对相邻平方数中，可能没有素数的区间至多有 $O((\log X)^3)$ 个。**

例如，$10^2$ 和 $11^2$ 之间有 5 个素数，分别是 101、103、107、109、113。勒让德猜想问的是，对每个正整数 $n$，在 $n^2$ 和 $(n+1)^2$ 之间能否至少找到一个素数。

这份 Lean 证明还控制了素数特别少的情况。记 $P(n)$ 为开区间 $(n^2,(n+1)^2)$ 内的素数个数。我们证明

$$
\#\left\{1\le n\le X:P(n)=0\right\}
\ \le\
\#\left\{1\le n\le X:P(n)\le\frac{n}{128\log n}\right\}
=O\!\left((\log X)^3\right).
$$

对数取自然底。$n=1$ 时按 Lean 的约定把右侧门槛取成 0。这里 $X$ 数的是区间个数，最后一个区间的右端点是 $(X+1)^2$。上界中有一个没有算出的常数，不能把 $(\log X)^3$ 直接当成例外的个数。

**推论**　即使把素数特别少的区间也计入，例外数除以任意固定正次幂 $X^\varepsilon$ 都趋于 0。取 $\varepsilon=1$，就得到例外占比趋于 0。这仍然允许例外存在，尚未证明完整的勒让德猜想。

[查看四个 Lean 结论](LegendreSparse.lean#L26-L52) · [如何计数](SquareWindow.lean#L26-L32) · [证明思路](#proof) · [复核命令](#reproduce)

作者为 [z2164565329-byte](https://github.com/z2164565329-byte) 与 OpenAI Codex，使用 [Lean 社区的黎曼猜想证明](https://github.com/leanprover-community/riemann-hypothesis/blob/cd181234705059a5719c24808d66945e79a23cab/src/Main.lean)。这是个人分支上的形式化结果，尚未经过同行评议，不主张首创。

## Legendre's conjecture outside a polylogarithmic exceptional set

Let $P(n)$ count primes strictly between consecutive squares. Among the first
$X$ such intervals, at most $O((\log X)^3)$ have fewer than or exactly
$n/(128\log n)$ primes. In particular the same bound holds for empty intervals.
The constant and the starting point are unspecified. This is an upper bound for
possible exceptions. It does not rule out even infinitely many exceptions.

The [conditional estimates](SquareDensity.lean#L68-L128) assume RH. The
[final applications](LegendreSparse.lean#L26-L52) use the community edition
of Levent Alpöge's proof with Claude. For the original question and a different
weakening via exponents above 2, see [Chamberland and Straub](https://arxiv.org/abs/2602.22502).

## Proof

1. **Fix a block.** Take $N\le n<2N$, $N\ge32$. Put $d=1/(32N)$ and
   $X_0=4N^2$. The [integrated estimate](ShortMeanSquare.lean) from the
   [previous project](VERIFY-SPARSE.md#proof) gives a nonnegative integrable
   function $F$ on $[0,X_0]$ with
   $\int F\le128 C N^3(1+\log(4N))^2$.
   In the low-mass case it satisfies $F(z)\ge z$ whenever
   $z\ge12$, $dz\ge1$ and $\psi(z(1+8d)(1+d))-\psi(z)\le7dz$.

2. **Separate primes from higher powers.** Write
   $E(n)=\psi(n^2)-\theta(n^2)$. This [nondecreasing function](SquareWindow.lean#L34-L44)
   counts the weighted contribution of higher prime powers and is bounded by
   $A n$. In a thin interval the contribution of primes is at most
   $P(n)\log((n+1)^2)\le n/32\le N/16$.
   Thus either $E(n+1)-E(n)\ge N/16$ or the whole interval has
   von Mangoldt mass at most $N/8$.

3. **Detect a deficit.** In the latter case, for every
   $n^2\le z\le n^2+N/2$, the [shorter interval](SquareWindow.lean#L77-L106)
   used to define the majorant lies inside the original one and $7dz\ge N/8$.
   So $F(z)\ge N^2$ on a segment of length $N/2$. In both cases we get the
   [same inequality](SquareCount.lean#L49-L69)

$$
N^3/2 \ \le\ \int_{n^2}^{(n+1)^2} F(z)\,dz
        +8N^2(E(n+1)-E(n)).
$$

4. **Sum over disjoint intervals.** Both terms on the right are nonnegative.
   Their sums telescope. Since $E(2N)\le 2AN$, the number of thin indices
   [in this block](SquareCount.lean#L113-L150) is at most
   $256C(1+\log(4N))^2+32A$. The finitely many small blocks are harmless.
   [Summing over powers of two](SquareDensity.lean#L49-L111) costs one
   additional logarithm.

## Reproduce

Use the pinned Lean toolchain and Python 3. Run at the repository root in a
POSIX shell with a fresh sibling directory for the additional Tau Ceti source.

```sh
git init ../TauCeti-source
git -C ../TauCeti-source fetch --depth=1 https://github.com/TauCetiProject/TauCeti.git 0866f4ca4376c22740f60d03a65c2e3929b4d4f4
git -C ../TauCeti-source checkout --detach FETCH_HEAD
lake exe cache get
lake build Main TauCeti.NumberTheory.Chebyshev.PrimeNumberTheorem $(python3 -c 'import json; print(" ".join(json.load(open("cramer-deps.json"))["dependencies"]))')
lake env python3 build_legendre.py ../TauCeti-source
```

[The script](build_legendre.py) verifies the pinned Tau Ceti sources through
[the Cramér build](VERIFY-CRAMER.md#reproduce), then compiles the seven
intermediate modules and the four modules in this result.
[VerifyLegendre.lean](VerifyLegendre.lean) checks twenty declarations,
including the community proof of RH. The only allowed axioms are
`propext`, `Classical.choice` and `Quot.sound`.
A local kernel replay of the four new modules checked 39 declarations,
including 31 theorems.
