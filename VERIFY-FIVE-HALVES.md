# A prime square between every two consecutive fifth powers

For every integer $n\ge 1$ there is a prime $p$ such that

$$
n^5 < p^2 < (n+1)^5.
$$

For instance, $10^5=100000<317^2=100489<161051=11^5$.
The [statement in natural numbers](FiveHalves.lean#L83-L92) has only one
hypothesis, $1\le n$. The proof applies to arbitrarily large integers.

The stronger [real-power theorem](FiveHalves.lean#L58-L72) allows **any real**
$x\ge1$ and **any real** $k\ge 5/2$ and gives a prime strictly inside

$$
x^k < p < (x+1)^k.
$$

This strengthens the exponent $3$ in the [earlier proof on this branch](CubePrimes.lean).
It uses the community Lean proof of RH. The final statements have no RH hypothesis.
This is a formalization result on a personal fork. The exponent $2$ of Legendre's
conjecture is outside this range. Stronger numerical thresholds appear in the
literature linked below.

### The short interval

1. Take $R\ge 256$, put $D=\log R-39/20$, $S=R+D$, $\delta=D/R$ and $r=1+\delta$.
   [RootWindow](RootWindow.lean#L33-L87) evaluates the main term of the geometric
   difference of Riesz sums at $x,xr,xr^2$, for $x=R^2$. The affine terms cancel.
   The term $x(r-1)r\log r$ is at least $x\delta^2$.
2. Combining the RH bound for the remainder with [explicit logarithmic estimates](ShortRoot.lean#L46-L103)
   gives $\psi(S^2)-\psi(R^2)>11R/25$. This quantity also counts powers of primes.
3. [LocalPrimePowers](LocalPrimePowers.lean#L106) removes that contribution.
   Since $S^2\le 2R^2$, at most one power of each prime can occur in $(R^2,S^2]$.
   A square has base in $(R,S]$. A higher power has base at most $R/6$.
   Hence the excess over $\theta(S^2)-\theta(R^2)$ is at most
   $\theta(S)-\theta(R)+\theta(R/6)\le R/8+7R/30<11R/25$.
   Thus [some prime lies in this interval](RootWindow.lean#L87-L89).

### From a short interval to all real powers

For $1\le t\le 65536$, [a chain of 90 primes](FiveHalvesSmall.lean) covers
the entire real interval. At each step from $a$ to $p$, Lean checks primality
and $32(p-a)^5\le3125a^3$. This gives $t<p\le t+(5/2)t^{3/5}$ for every
$t\in[a,p)$. No external prime-gap table is needed.

For larger arguments the tangent inequality $\log u\le u-1$ at
$u=R^{1/5}/4$ gives $D\le (5/4)R^{1/5}$. With the small range this yields,
for **every** real $R\ge1$, a prime in

$$
R^2 < p \le \left(R+\tfrac54 R^{1/5}\right)^2.
$$

Take $R=x^{k/2}$. For $k\ge 5/2$, the increment is at most
$(k/2)x^{k/2-1}$. Strict Bernoulli gives the desired open right endpoint.
Specializing to $k=5/2$ and squaring gives the integer statement.

### Reproduce

Use Git, Python 3 and the Lean toolchain pinned by this fork. From the repository root,
in a POSIX shell with a fresh sibling directory for the Tau Ceti sources, run

```sh
git init ../TauCeti-source
git -C ../TauCeti-source fetch --depth=1 https://github.com/TauCetiProject/TauCeti.git 0866f4ca4376c22740f60d03a65c2e3929b4d4f4
git -C ../TauCeti-source checkout --detach FETCH_HEAD
lake exe cache get
lake build Main $(python3 -c 'import json; print(" ".join(json.load(open("cramer-deps.json"))["dependencies"]))')
lake env python3 build_five_halves.py ../TauCeti-source
```

[The build script](build_five_halves.py) uses the [pinned dependencies](VERIFY-CRAMER.md#reproduce),
compiles the seven modules on top of them and runs [13 axiom checks](VerifyFiveHalves.lean).
It accepts only `propext`, `Classical.choice` and `Quot.sound`, requiring all three
for each listed result. On the development machine the five new modules were
also replayed with the Lean kernel and their transitive dependencies checked
in batches to limit peak memory.

### Context and credit

* [Primes Between Consecutive Cubes in Lean](https://arxiv.org/abs/2612.13952)
  formalizes the cube result by a different argument.
* [Primes between consecutive real powers under the Riemann hypothesis](https://arxiv.org/abs/2612.04283)
  gives the stronger exponent 2.2158 with closed endpoints. See also
  [the 11/5 result for integral bases](https://charlesponeill.com/maths-releases/legendre/).
* The [community Lean proof](https://github.com/leanprover-community/riemann-hypothesis/blob/cd181234705059a5719c24808d66945e79a23cab/src/Main.lean)
  is due to Levent Alpöge with Claude. See the [community verification report](https://leanprover-community.github.io/blog/posts/riemann-hypothesis/).
  This branch keeps the RH sources and dependency pins unchanged.
* This proof reuses the RH error bound from [#72915](https://github.com/TauCetiProject/TauCeti/pull/72915)
  and a strict Bernoulli lemma from [#73259](https://github.com/TauCetiProject/TauCeti/pull/73259).
  The present argument and its numerical constants are in the five new modules above.
* Formalization by z2164565329-byte with OpenAI Codex.
