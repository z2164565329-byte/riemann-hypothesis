# A single logarithm in the Short GRH main inequality

For the same admissible data as in the [community version at cd18123](https://github.com/leanprover-community/riemann-hypothesis/blob/cd181234705059a5719c24808d66945e79a23cab/src/New/Reduction/MainInequality.lean),
write $L=\log b$. This branch proves

$$m\,\mathrm{rem} \le 9 e^{256} f a L,\qquad 10^{10000}\cdot(9e^{256} f a L)< f a L^5.$$

The [first theorem](src/New/Reduction/MainInequality.lean#L180-L220) bounds the signed total remainder.
The [second](src/New/Reduction/MainInequality.lean#L222-L243) compares the two right sides.
[The definition of the unit of loss](src/New/Reduction/Data/AdmissibleData.lean#L274-L275)
includes the exponential constant. The comparison holds because the data
already require $\log L\ge100\,P.\mathrm{constantBound}\ge 6400$.
The old estimate follows by weakening the new one.

This is a bound inside a proof with very large parameters. The factor
$10^{10000}$ measures the improvement in that upper bound only. It does
not measure the true remainder, prime gaps, runtime or progress toward a new
statement of the Riemann hypothesis.

## What changes for the prime sum

The [pointwise two-cutoff estimate](src/New/Reduction/OneSidedBound.lean#L47-L106)
now has the form

$$R_{q_0}(x)\le \frac{9e^{256}\,\varphi(q_0)L^2}{m}
+ |R_{q_0}(x_1)| + L |R_1(x_1)|.$$

The old first term was $\varphi(q_0)L^6/m$. Both other terms are unchanged.
The proof first keeps the signs of the two remainders and the exact ratio of
place counts. Only the last step uses an upper bound for the ratio.
The rest of the proof uses the original weaker integer estimate.

## Why two selections help

Let $d$ be the target dimension. [Select the first family](src/New/Reduction/MainInequality.lean#L78-L143)
at scale $x$, spanning at least $(1-4/x^2)d$ dimensions. Extend it by choosing
a basis in the quotient at scale $b$. The combined family has rank at least
$(1-4/b^2)d$, and at most $4d/x^2$ vectors are added in the extension.

In the [index estimate for the second family](src/New/Reduction/ShortAndEnough.lean#L342-L443),
charge the level prime per translated source, and the exceptional primes
per **added vector**. This separates two costs that need different multipliers.
The [lattice lemma](src/New/Reduction/Lattices/TwistedLattice.lean#L257-L286)
lets the two contributions be summed without charging the full source cost
to every new vector.

| Cost per target dimension | Bound in units of $faL$ |
| --- | ---: |
| First selection | 510 |
| Extension at the level prime | 30 |
| Extension away from the level | 68 |
| Total | 608 |

The two scale comparisons used here are $\log x\log x_1\le L$ and
$m\log x_1\le x^2 L$. After the [covolume comparison](src/New/Reduction/CovolumeComparison.lean#L43-L93)
the height, index and missing rank all fit within nine units of loss.

## How to check the dependency

Following the constants in the compiled proof gives the path

```text
riemannHypothesis
  New.grh
    New.eventually_primeRemainder_le_mul_rpow
      New.eventually_primeRemainder_natCast_le
        New.Data.primeRemainder_le
          New.Data.primeRemainder_le_log_square
            New.star_inequality_linear
              New.CovolumeComparison.weightedRemainder_le_nine_mul
```

The numerical comparison is a separate theorem. The proof of RH does not
need to quantify how much smaller the new bound is.

## Checks performed

The build of `Main` completed. The transitive dependency check above reads
proof bodies from the compiled modules. Kernel replay on the 128 modules
affected by the 32 changed Lean sources included the two new estimates,
the numerical comparison, `New.grh` and `riemannHypothesis`. A separate
axiom check covered 10,014 declarations, including eight compiler-generated
partial helpers. It found no axioms beyond `propext`, `Classical.choice` and
`Quot.sound`.

## Reproduce with the pinned Lean toolchain

Use the dependencies in the manifest. Run these commands from the repository root in Bash.

```bash
lake exe cache get
lake build Main
lake env lean --tstack=400000 --stdin <<'LEAN'
import Main
import New.Reduction.MainInequality
import New.Reduction.OneSidedBound

#print New.Data.errorUnit
#check New.star_inequality_linear
#check New.star_linear_bound_comparison
#check New.Data.primeRemainder_le_log_square
#print axioms New.star_inequality_linear
#print axioms New.star_linear_bound_comparison
#print axioms New.Data.primeRemainder_le_log_square
#print axioms New.grh
#print axioms riemannHypothesis
LEAN
```

## Provenance

The original proof is by Levent Alpöge with Claude, in the edition maintained by
the Lean community. This fork builds on four proposed changes by
[z2164565329-byte](https://github.com/z2164565329-byte), prepared with OpenAI Codex.

* [#21072](https://github.com/leanprover-community/riemann-hypothesis/pull/21072) tightens the last path bound.
* [#21073](https://github.com/leanprover-community/riemann-hypothesis/pull/21073) reduces the loss in Theorem C.
* [#21074](https://github.com/leanprover-community/riemann-hypothesis/pull/21074) counts exceptional twists in the one-sided criterion.
* [#21075](https://github.com/leanprover-community/riemann-hypothesis/pull/21075) sharpens the size and index estimates in Theorem A.

The [earlier quadratic version](https://github.com/z2164565329-byte/riemann-hypothesis/blob/fd562bc0baea9334957c19577f7187978f0ac2b0/VERIFY-QUADRATIC.md)
uses one selection. The present branch uses the refined first-family index from
[#21075 at fc6f239](https://github.com/leanprover-community/riemann-hypothesis/pull/21075/commits/fc6f239d545699a92fdea060c90ff3b7c54d6b40).
Its combined single-logarithm result is published in this fork. The four
proposals above have their own scopes and review histories.
