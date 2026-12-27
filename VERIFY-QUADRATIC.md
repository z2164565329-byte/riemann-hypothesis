# A quadratic remainder bound inside the Short GRH proof

[The strengthened inequality](src/New/Reduction/MainInequality.lean#L137-L179) is

$$m\,\mathrm{rem}\le 10249 f a (\log b)^2.$$

Compare the [community proof at cd18123](https://github.com/leanprover-community/riemann-hypothesis/blob/cd181234705059a5719c24808d66945e79a23cab/src/New/Reduction/MainInequality.lean).
It bounds the same signed quantity above by $f a (\log b)^5$. On the admissible
range $L=\log b\ge16384$, the new right side is less than one part in
429 million of the original right side, since $10249\cdot429000000<16384^3$.
This comparison concerns one upper bound. It makes no assertion about actual
errors, execution time or the strength of the statement of RH.

## Where the improvement enters

The term for `riemannHypothesis` depends on these declarations in order.

```text
New.grh
  New.eventually_primeRemainder_le_mul_rpow
    New.eventually_primeRemainder_natCast_le
      New.Data.primeRemainder_le
        New.star_inequality
          New.star_inequality_quadratic
            New.CovolumeComparison.weightedRemainder_le_log_square
```

Put $u=f a L^2$. The [frame height](src/New/OneLift/ComparisonOperator/FirstFactors.lean)
now has scale $e^{160} f m b L$, with one logarithm saved. Together with the
[row estimate](src/New/UpperBound/Size/RowCost.lean), this allows the upper
and lower covolume losses to be bounded by $3u$ and $5u$, respectively.
Each of the two index charges costs at most $2560\log(1+2b^2) f a L$
per target dimension. The [comparison](src/New/Reduction/CovolumeComparison.lean)
accounts for the rank deficit before dividing by the attained dimension.
The old fifth-power estimate follows by weakening the conclusion alone.

## Reproduce with the pinned toolchain

Use the Lean version specified in `lean-toolchain` and the pinned dependencies.
From the repository root, run the following commands in Bash.

```bash
lake exe cache get
lake build Main
lake env lean --tstack=400000 --stdin <<'LEAN'
import Main
import New.Reduction.MainInequality
#print New.star_inequality_quadratic
#print axioms New.star_inequality_quadratic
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

The [previous cubic version](https://github.com/z2164565329-byte/riemann-hypothesis/blob/13012a9b61b82af6ecd7278f6661682328c7b2d2/VERIFY-CUBIC.md)
records the first integration. This branch keeps the earlier index estimate
from #21075. It does not require the later refinement to the smaller cutoff.
The quadratic theorem here is a separate fork result. The linked pull requests
have their own scopes and review histories.
