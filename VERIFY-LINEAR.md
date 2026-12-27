# Short GRH main inequality with one logarithm and an explicit constant

**在社区黎曼猜想形式化证明的同一组参数下，主不等式里误差上界的对数幂次从五次降到一次。**
在允许的全部参数范围内，原上界都超过新上界的 $10^{10000}$ 倍。
沿本分支编译后的最终定理 `riemannHypothesis` 回溯，可以直接找到这条估计。
原证明由 Levent Alpöge 与 Claude 完成。本分支是 [z2164565329-byte](https://github.com/z2164565329-byte)
和 OpenAI Codex 做的改进，仅衡量这一步的上界。

For the same admissible data as in the [community version at cd18123](https://github.com/leanprover-community/riemann-hypothesis/blob/cd181234705059a5719c24808d66945e79a23cab/src/New/Reduction/MainInequality.lean),
write $L=\log b$. This branch proves

$$m\,\mathrm{rem} \le 9 e^{20} f a L,\qquad 10^{10000}\cdot(9e^{20} f a L)< f a L^5.$$

The [first theorem](src/New/Reduction/MainInequality.lean#L181-L234) bounds the signed total remainder.
The [second](src/New/Reduction/MainInequality.lean#L236-L258) compares the two right sides.
[The definition of the unit of loss](src/New/Reduction/Data/AdmissibleData.lean#L274-L275)
includes the exponential constant. The comparison holds because the data
already require $\log L\ge100\,P.\mathrm{constantBound}\ge 6400$.
The old estimate follows by weakening the new one.

This is a bound inside a proof with very large parameters. The factor
$10^{10000}$ measures the improvement in that upper bound only. It does
not measure the true remainder, prime gaps, runtime or progress toward a new
statement of the Riemann hypothesis.

The [previous single-logarithm bound](https://github.com/z2164565329-byte/riemann-hypothesis/blob/d47f35da817fafc7a2b2cb6bfa5ebba4b7852ef7/VERIFY-LINEAR.md)
had the same shape with $e^{256}$ instead of $e^{20}$. Its right side is
$e^{236}\approx 3.12\times 10^{102}$ times the current one. Both comparisons concern the same upper bound and should be quoted separately.

## What changes for the prime sum

The [pointwise two-cutoff estimate](src/New/Reduction/OneSidedBound.lean#L47-L106)
now has the form

$$R_{q_0}(x)\le \frac{9e^{20}\,\varphi(q_0)L^2}{m}
+ |R_{q_0}(x_1)| + L |R_1(x_1)|.$$

The old first term was $\varphi(q_0)L^6/m$. Both other terms are unchanged.
The proof first keeps the signs of the two remainders and the exact ratio of
place counts. Only the last step uses an upper bound for the ratio.
The rest of the proof uses the original weaker integer estimate.

## Why two selections help

Let $d$ be the target dimension. At any scale $2\le c\le b$, the
[restricted spreading argument](src/New/Reduction/RestrictedSpanning.lean#L153-L229)
gives [a family of translates](src/New/Reduction/ShortAndEnough.lean#L447-L495)
costing at most $2d\log(2c^2)$ in units of source dimension. Its images cover at
least $(1-1/c^2)d$ dimensions. The case $c=b$ is Theorem B.

[Select the first family](src/New/Reduction/MainInequality.lean#L90-L144)
at scale $x$, spanning at least $(1-1/x^2)d$ dimensions. Extend it by choosing
a basis in the quotient at scale $b$. The combined family has rank at least
$(1-1/b^2)d$, and at most $d/x^2$ vectors are added in the extension.

In the [index estimate for the second family](src/New/Reduction/ShortAndEnough.lean#L343-L438),
charge the level prime per translated source, and the exceptional primes
per **added vector**. This separates two costs that need different multipliers.
The [lattice lemma](src/New/Reduction/Lattices/TwistedLattice.lean#L257-L286)
lets the two contributions be summed without charging the full source cost
to every new vector.

| Cost per target dimension | Bound in units of $faL$ |
| --- | ---: |
| First selection | 1/4 |
| Extension at the level prime | 33/4 |
| Extension away from the level | 1/2 |
| Total | 9 |

The two scale comparisons used here are $1000\log x\log x_1\le L$ and
$34m\log x_1\le x^2 L$. See the [full calculation](src/New/Reduction/CovolumeComparison.lean#L54-L83).
Costs for the final [covolume comparison](src/New/Reduction/CovolumeComparison.lean#L85-L104)
use a different unit $E=e^{20}faL$. Theorem A costs $3E$, Theorem C costs
$5E$ and the index is at most $E/4$ per target dimension. Accounting for
the index twice and for the missing dimensions leaves the total at most $9E$.

To bring the constant down, the proof uses
[the size of the level](src/New/OneLift/ComparisonOperator/FirstFactors.lean#L194-L215)
directly, reserves a smaller height for the frame and bounds
[the sum of local defects](src/New/Congruences/FitTwistsExist.lean#L179-L195)
with coefficient $4\cdot 10^6\cdot 24$.

## How to check the dependency

[TraceLinear.lean](TraceLinear.lean) reads the compiled proof bodies and fails if any edge below is missing. It also checks both selections used in the main inequality.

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

The same trace from `New.star_inequality_linear` reaches
`New.Data.enough_forms`, `New.Data.frameHeight_lower`,
`New.Data.logM_frame_le` and `New.Selmer.sum_localDefectBound_mul_log_le`.
The numerical comparison is a separate theorem. The proof of RH does not
need to quantify how much smaller the new bound is.

## Checks performed

The build of `Main` completed. The transitive dependency check above reads
proof bodies from the compiled modules. Kernel replay on the 129 modules
affected by the 33 changed Lean sources included the two new estimates,
the numerical comparison, `New.grh` and `riemannHypothesis`. A separate
axiom check started from 10,016 distinct declarations, including eight
compiler-generated helpers omitted by kernel replay. It visited 272,684
declarations in total. Their only axioms were `propext`, `Classical.choice` and
`Quot.sound`.

## Reproduce with the pinned Lean toolchain

Use the dependencies in the manifest. Run these commands from the repository root in Bash.

```bash
lake exe cache get
lake build Main
lake env lean --run TraceLinear.lean
lake env lean --tstack=400000 --stdin <<'LEAN'
import Main
import New.Reduction.MainInequality
import New.Reduction.OneSidedBound

#print New.Data.errorUnit
#check New.Data.enough_forms
#check New.Data.frameHeight_lower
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
the Lean community. This fork builds on five proposed changes by
[z2164565329-byte](https://github.com/z2164565329-byte), prepared with OpenAI Codex.

* [#21072](https://github.com/leanprover-community/riemann-hypothesis/pull/21072) tightens the last path bound.
* [#21073](https://github.com/leanprover-community/riemann-hypothesis/pull/21073) reduces the loss in Theorem C.
* [#21074](https://github.com/leanprover-community/riemann-hypothesis/pull/21074) counts exceptional twists in the one-sided criterion.
* [#21075](https://github.com/leanprover-community/riemann-hypothesis/pull/21075) sharpens the size and index estimates in Theorem A.
* [#21077](https://github.com/leanprover-community/riemann-hypothesis/pull/21077) sharpens the local defect estimate.

The restricted spanning lemma used for Theorem B was submitted separately in
[Tau Ceti #73260](https://github.com/TauCetiProject/TauCeti/pull/73260).

The [earlier quadratic version](https://github.com/z2164565329-byte/riemann-hypothesis/blob/fd562bc0baea9334957c19577f7187978f0ac2b0/VERIFY-QUADRATIC.md)
uses one selection. The present branch uses the refined first-family index from
[#21075 at fc6f239](https://github.com/leanprover-community/riemann-hypothesis/pull/21075/commits/fc6f239d545699a92fdea060c90ff3b7c54d6b40).
Its combined single-logarithm result is published in this fork. The individual
proposals above have their own scopes and review histories.
