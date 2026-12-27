# 任给 100 位开头，有多少个 206 位素数？

**任意写一个 100 位正整数，首位非零。在它后面补 106 位，有超过 $6\times10^{99}$ 种不同的填法能得到素数。**

[100 位定理](PrimePrefix.lean#L156-L161) · [任意长度的条件](PrimePrefix.lean#L141-L147) · [具体素数的证书](PiPrime.lean#L137-L143) · [素数间隔与计数](PrimeWindow.lean#L936-L960)

比如取圆周率的前 100 位有效数字，包含开头的 3。把下面两行连起来，就得到一个 206 位素数。第二行开始的两个零要保留。

```text
3141592653589793238462643383279502884197169399375105820974944592307816406286208998628034825342117067
0035697571349611984692942979981083346170186829245403164770404131838427971506103965822539250252711913848833
```

Lean 分别证明了[这个数是素数](PiPrime.lean#L68-L76)和[第一行等于圆周率的前 100 位](PiPrime.lean#L118-L142)。这个例子仅依赖 Mathlib。

普遍结论使用了社区已有的黎曼猜想证明。把 100 位换成 **一亿位**，再补一亿零 18 位，仍有超过 $6\times10^{99\,999\,999}$ 种填法。这是[同一条定理](PrimePrefix.lean#L149-L154)取 $s=8$ 的结果。

本分支由 [z2164565329-byte](https://github.com/z2164565329-byte) 借助 OpenAI Codex 完成。下面列出了证明思路、原始工作和复核命令。

## Primes with prescribed initial digits

Let $n$ be any positive integer of $d$ digits. Choose an integer $k\ge 0$ with
$d+k\ge3$ and $19(d+k)\le2\cdot10^k$. More than $6\cdot10^{d-1}$ primes
of length $2(d+k)$ begin with $n$. The exact test is integer division by $10^{d+2k}$.
In particular $d=10^s$, $k=s+1$ work for every $s\ge2$.

The proof counts distinct primes in a finite set. Its two key estimates are

$$
\pi(x+\sqrt{x}\log x)-\pi(x) > \frac{\sqrt{x}}{\log x}
\quad(x\ge 65536),\qquad
p_{j+1}-p_j\le\sqrt{p_j}\log p_j \quad(p_j>3).
$$

Here $\log$ denotes the natural logarithm. The forward interval contains a prime
for every real $x\ge4$, and $(x-\sqrt{x}\log x,x]$ contains one for $x\ge2$.
The latter implies [Dudek's theorem with coefficient $4/\pi$](https://arxiv.org/pdf/1402.6417#page=2)
and the earlier Ramaré–Saouter bound. These are short-interval results.
Cramér's conjecture concerns the much smaller gap scale $(\log p)^2$.

### From zeta zeros to decimal digits

1. Use the first Riesz formula to [sum the reciprocal weights](PrimeWindow.lean#L170-L202)
   of all nontrivial zeta zeros with multiplicity. The sum of $1/(\rho(1-\rho))$
   is $2+\gamma-\log(4\pi)$. On the critical line, a geometric second difference
   gives an exact absolute weight determined by the zero series at just $1$ and $r$.
2. [Evaluate at a ratio below the first prime](PrimeWindow.lean#L301-L398).
   For $R=\sqrt{x}\ge256$ choose $r=1+(\log R-1/8)/R$.
   The [resulting window](PrimeWindow.lean#L492-L609) ends by $x+R\log x$.
   The increase of the Chebyshev function $\psi$ exceeds $2.49R$.
3. [Bound the higher prime powers locally](PrimeWindow.lean#L406-L479).
   In an interval $(x,y]$ with $y\le2x$, each prime base contributes at most once
   to the increase of $\psi-\theta$. Its cost is bounded in total by $\theta(\sqrt y)$.
   This leaves [enough weight on primes](PrimeWindow.lean#L618-L660) for the stated count.
   For the gap bound, [69 prime endpoints](PrimeWindow.lean#L686-L816) cover the smaller arguments.
4. [Take $x=n\cdot10^{d+2k}$](PrimePrefix.lean#L90-L121). The window fits strictly inside
   the decimal block because $\sqrt{x}\le10^{d+k}$ and $\log x\le10^k/2$.
   The lower estimate $\sqrt{x}\ge3\cdot10^{d-1+k}$ gives the claimed cardinality.

### Check the example with Mathlib alone

[PiPrime.lean](PiPrime.lean) uses Machin's identity with rational bounds from alternating
series. For primality it certifies a witness $a$ with
$a^{2^{341}}\equiv -1 \pmod{p}$. Each prime divisor of this odd integer must then
exceed $2^{342}$. Its square would be too large to be the least prime divisor of a
composite $p$. The modular arithmetic and rational comparisons are kernel reductions.

At the repository root, after obtaining the pinned Mathlib cache, run in a POSIX shell.

```sh
lake env lean -j1 -o PiPrime.olean PiPrime.lean
lake env sh -c 'LEAN_PATH="$PWD:$LEAN_PATH" lean -j1 VerifyPi.lean'
```

### Check the general theorem

Use the repository's Lean toolchain, Git and Python 3. Start with a fresh sibling
directory for the additional Tau Ceti source snapshot.

```sh
git init ../TauCeti-source
git -C ../TauCeti-source fetch --depth=1 https://github.com/TauCetiProject/TauCeti.git 0866f4ca4376c22740f60d03a65c2e3929b4d4f4
git -C ../TauCeti-source checkout --detach FETCH_HEAD
lake exe cache get
lake build Main $(python3 -c 'import json; print(" ".join(json.load(open("cramer-deps.json"))["dependencies"]))')
lake env python3 build_prime_prefix.py ../TauCeti-source
```

[The script](build_prime_prefix.py) reuses the [Cramér build and digest checks](VERIFY-CRAMER.md#reproduce)
and compiles both new modules. [VerifyPrefix.lean](VerifyPrefix.lean) reads the proof
bodies of the named results. All eleven axiom checks produced exactly
`propext`, `Classical.choice` and `Quot.sound`. The final theorems have no RH assumption.

### Attribution

The proof of RH here is the [Lean community edition of Levent Alpöge's work with Claude](https://github.com/leanprover-community/riemann-hypothesis/blob/cd181234705059a5719c24808d66945e79a23cab/src/Main.lean).
The source tree under `src/` and the dependency pins are unchanged.
The short-interval deduction, decimal-prefix corollary and concrete example were
prepared by [z2164565329-byte](https://github.com/z2164565329-byte) with OpenAI Codex.
They build on the work submitted to Tau Ceti in [#72844](https://github.com/TauCetiProject/TauCeti/pull/72844)
and [#72915](https://github.com/TauCetiProject/TauCeti/pull/72915).
This is an independent application in a personal fork.
