# How far apart can consecutive primes be?

[Consecutive prime gaps](Cramer.lean#L807-L811) · [Prime counts](Cramer.lean#L801-L805) · [Primes on both sides](Cramer.lean#L813-L818) · [Axiom check](VerifyCramer.lean)

For consecutive primes $p < q$, Cramér's theorem gives a constant $C>0$ independent of $p$ such that

$$
q-p \le C\sqrt{p}\log p.
$$

In fact, the Lean proof here establishes a counting result. For **every real $x\ge 2$**,
the interval $(x, x+C\sqrt{x}\log x]$ contains **more than $\sqrt{x}$ primes**.
There is also a prime in $(x-C\sqrt{x}\log x,x]$ and one in $(x,x+C\sqrt{x}\log x]$.
Each statement asserts the existence of a positive constant. No numerical value is claimed.

This is a formalization of a classical consequence of the Riemann hypothesis.
For the classical result, see [Dudek, *On the Riemann Hypothesis and the Difference Between Primes*, Theorem 1](https://arxiv.org/pdf/1402.6417#page=2).
Cramér's **conjecture** concerns the much smaller scale $(\log p)^2$ and is outside this result.

## What this branch proves

[z2164565329-byte](https://github.com/z2164565329-byte) with OpenAI Codex formalized the deduction in
[Tau Ceti PR #72844](https://github.com/TauCetiProject/TauCeti/pull/72844). That submission takes
RH as a hypothesis so that it can be used independently of this repository.
This branch combines the six proof sections into one file, includes two auxiliary Chebyshev lemmas
from Tau Ceti and applies the existing
[community theorem by Levent Alpöge with Claude](https://github.com/leanprover-community/riemann-hypothesis/blob/cd181234705059a5719c24808d66945e79a23cab/src/Main.lean#L1-L9).
All three final statements are unconditional. The community proof under `src/` and its
dependency pins are unchanged.

## Why a single logarithm suffices

1. Take a [geometric second difference](Cramer.lean#L289-L347) of the first Riesz sum at
   $x,xr,xr^2$ with coefficients $r,-(1+r),1$. Affine terms cancel, leaving a triangular
   weight supported between $x$ and $xr^2$.
2. For each zero $\rho$, the numerator [factors](Cramer.lean#L198-L265) as
   $(r^\rho-1)(r^\rho-r)$ times a power of $x$. This offsets both small denominators
   in the explicit formula. [Sum over height bands](Cramer.lean#L70-L153) with the weight
   $(T+|\operatorname{Im}\rho|)^{-2}$, saving a logarithm.
3. [Estimate prime powers and the bounded range](Cramer.lean#L535-L666). In general, if
   $1/2\le\sigma<1$ and there are no zeros to the right of $\sigma$, the argument gives
   [more than $x^\sigma$ primes](Cramer.lean#L747-L754) at scale $x^\sigma\log x$.
4. [Specialize to RH](Cramer.lean#L756-L791), deduce a consecutive-gap bound starting at 2,
   then transfer it to intervals on both sides of any real $x\ge 2$.

## Reproduce

Start at the root of this branch with Git, Python 3 and the repository's Lean toolchain
(4.38.0-rc2). Use the checked-in `lake-manifest.json`. Run in a POSIX shell with a fresh
sibling directory for the separate Tau Ceti sources.

```sh
git init ../TauCeti-source
git -C ../TauCeti-source fetch --depth=1 https://github.com/TauCetiProject/TauCeti.git 0866f4ca4376c22740f60d03a65c2e3929b4d4f4
git -C ../TauCeti-source checkout --detach FETCH_HEAD
lake exe cache get
lake build Main $(python3 -c 'import json; print(" ".join(json.load(open("cramer-deps.json"))["dependencies"]))')
lake env python3 build_cramer.py ../TauCeti-source
```

The RH proof pins [an earlier Tau Ceti revision](https://github.com/TauCetiProject/TauCeti/tree/234714a1a489a8e5fb9e014c0882eb7973da31ee).
[The build script](build_cramer.py) reads the additional source files from
[0866f4ca](https://github.com/TauCetiProject/TauCeti/tree/0866f4ca4376c22740f60d03a65c2e3929b4d4f4),
renames imports of the 105 additional modules to `Bridge`, and adapts six modules to the
pinned API. This includes isolating the newer ideal norm lemmas under a separate name so
that they coexist with the specialized results already present in private RH imports. It checks [the SHA-256 manifest](cramer-deps.json) for the inputs and the generated
sources before compiling them under `.lake/build/cramer`. No installed package is modified.

The final step reads proof bodies and checks the transitive axioms of the community RH theorem,
the conditional counting theorem and all three applications. Each must use exactly
`propext`, `Classical.choice` and `Quot.sound`. There is no added RH axiom or `sorryAx`.
