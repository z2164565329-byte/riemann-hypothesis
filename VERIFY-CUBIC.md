# A cubic error term in the Short GRH main inequality

The point of this branch is the estimate [`New.star_inequality_cubic`](src/New/Reduction/MainInequality.lean#L137).
For every admissible datum it gives

$$m\,\mathrm{rem}\leq 9 f a (\log b)^3.$$

The [community baseline](https://github.com/leanprover-community/riemann-hypothesis/blob/cd181234705059a5719c24808d66945e79a23cab/src/New/Reduction/MainInequality.lean)
uses $f a (\log b)^5$. Here $\mathrm{rem}$ is the **signed, one-sided** total
remainder in the proof. This inequality compares the bounds on that quantity.
It does not change the statement of RH or GRH and is not a claim about runtime.

## How the powers are saved

Write $u=f a (\log b)^3$. The size loss in Theorem A is at most $3u$, and the
lower covolume loss in Theorem C is at most $5u$. Each translate costs at most
$512 f a\log b$ per source dimension in Theorem A. Theorem B charges at most
$5\log(1+2b^2)$ source dimensions per target dimension. The two index charges
therefore cost at most $5120\log(1+2b^2) f a\log b$. For $\log b\ge16384$, all
three losses fit in $9u$ after accounting for the dimension deficit.

The [comparison](src/New/Reduction/CovolumeComparison.lean) keeps the deficit
term until its sign is known. The original `New.star_inequality` is now a
corollary, so the downstream proof continues to use the same interface.

## Reproduce

Use the Lean version specified in `lean-toolchain` and the pinned dependencies.
From the repository root, run the following commands in Bash.

```bash
lake exe cache get
lake build Main
lake env lean --tstack=400000 --stdin <<'LEAN'
import Main
import New.Reduction.MainInequality
#print New.star_inequality_cubic
#print axioms New.star_inequality_cubic
#print axioms New.grh
#print axioms riemannHypothesis
LEAN
```

## Provenance

The original proof is by Levent Alpöge with Claude, in the edition maintained by
the Lean community. This fork combines four proposed changes by
[z2164565329-byte](https://github.com/z2164565329-byte), prepared with OpenAI Codex.

* [#21072](https://github.com/leanprover-community/riemann-hypothesis/pull/21072) tightens the last path bound.
* [#21073](https://github.com/leanprover-community/riemann-hypothesis/pull/21073) reduces the loss in Theorem C.
* [#21074](https://github.com/leanprover-community/riemann-hypothesis/pull/21074) counts exceptional twists in the one-sided criterion.
* [#21075](https://github.com/leanprover-community/riemann-hypothesis/pull/21075) sharpens the size and index estimates in Theorem A.

The extra step here is to combine the improved inputs **before** rounding the
individual errors up. The scale comparison is also proposed independently in
[Tau Ceti #72582](https://github.com/TauCetiProject/TauCeti/pull/72582).
Its cubic specialization uses the improved inputs. With only the original
inputs that PR gives $45 f a (\log b)^4$. This branch is an integration of the
changes, separate from upstream review and acceptance.
