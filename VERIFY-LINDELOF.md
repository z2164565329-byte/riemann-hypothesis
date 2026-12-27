# The Lindelöf hypothesis in Lean

[Critical line](Lindelof.lean#L476-L480) · [Closed half-plane](Lindelof.lean#L482-L488) · [Reciprocal in the interior](Lindelof.lean#L490-L496) · [Axiom check](VerifyLindelof.lean)

For every $\varepsilon > 0$ there is a constant $C_\varepsilon>0$ such that

$$
|\zeta(\sigma + it)| \le C_\varepsilon |t|^\varepsilon
\qquad (\sigma \ge 1/2,\quad |t|\ge 2).
$$

The critical line gives the classical Lindelöf hypothesis. The same estimate also holds for
$1/|\zeta(\sigma+it)|$ if $\sigma\ge 1/2+\delta$, with a constant that may depend on $\delta>0$.
The restriction on the reciprocal matters because the critical line contains zeros.

## What this branch contributes

This is a downstream Lean formalization by [z2164565329-byte](https://github.com/z2164565329-byte)
with OpenAI Codex. The three results at the end of `Lindelof.lean` are unconditional theorem
statements. They use the actual theorem `riemannHypothesis` in
[the unchanged community edition of the proof by Levent Alpöge with Claude](https://github.com/leanprover-community/riemann-hypothesis/blob/cd181234705059a5719c24808d66945e79a23cab/src/Main.lean#L1-L9).
The [joint statement by Lean FRO and the Mathlib Initiative](https://leanprover-community.github.io/blog/posts/riemann-hypothesis/)
describes verification of the original RH proof.

The new formalization proves the classical implication from a zero-free half-plane.
[The corresponding Tau Ceti contribution](https://github.com/TauCetiProject/TauCeti/pull/72558)
is independent of this repository and keeps RH as a premise.
This branch collects its proof and the two auxiliary complex analysis lemmas in one file,
then discharges that premise using the pinned community theorem. It leaves all files under
`src` unchanged.

## Proof map

1. [Choose a holomorphic logarithm](Lindelof.lean#L140-L153) on a disc inside the zero-free region.
   Apply Borel–Carathéodory on two nested discs and interpolate by Hadamard's three-circles theorem.
2. [Control the logarithm of the modulus](Lindelof.lean#L245-L290) by a strictly sublinear
   power of $\log |t|$ plus a constant. This gives simultaneous subpower estimates for
   [zeta and its reciprocal](Lindelof.lean#L311-L329).
3. [Interpolate zeta itself](Lindelof.lean#L421-L457) across a smaller disc which reaches
   the boundary. Choosing the inner radius close enough to the intermediate radius makes
   the cost of polynomial growth on the outer circle arbitrarily small.
4. [Apply RH](Lindelof.lean#L460-L496) and take $\sigma=1/2$. The `cobounded ℝ` filter
   covers both ends of the critical line.

## Reproduce

Use the repository's `lean-toolchain` and `lake-manifest.json` (Lean 4.38.0-rc2).
From this branch's root, with the usual Lean toolchain installed, run

```sh
lake exe cache get
lake build Main \
  TauCeti.Analysis.Complex.Annulus.ThreeCircles \
  TauCeti.Analysis.Complex.BorelCaratheodory \
  TauCeti.Analysis.Complex.BranchLogRoot \
  TauCeti.NumberTheory.LSeries.RiemannZeta.Bounds \
  TauCeti.NumberTheory.LSeries.RiemannZeta.RiemannHypothesis
lake env lean --tstack=400000 -DautoImplicit=false -DrelaxedAutoImplicit=false \
  -o .lake/build/lib/lean/Lindelof.olean Lindelof.lean
lake env lean --tstack=400000 VerifyLindelof.lean
```

The last file imports proof bodies. It checks the original RH theorem, the conditional
implication, and each of the three unconditional theorems. For each, the expected
axioms are exactly `propext`, `Classical.choice`, and `Quot.sound`.
There is no `sorryAx` and no added axiom for RH.
