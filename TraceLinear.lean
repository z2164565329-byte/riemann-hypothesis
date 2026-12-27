import Lean

open Lean System

/-- Include the theorem bodies in module-mode files, which live in the private section. -/
private def readFull (file : FilePath) : IO ModuleData := do
  unless ← (OLeanLevel.private.adjustFileName file).pathExists do
    let (base, _) ← readModuleData file
    if base.isModule then throw (IO.userError s!"missing private data for {file}")
    return base
  let parts ← readModuleDataParts #[file,
    OLeanLevel.server.adjustFileName file, OLeanLevel.private.adjustFileName file]
  let some (data, _) := parts.back? | throw (IO.userError s!"missing data for {file}")
  return data

/-- Check each edge in the main argument against compiled proof bodies. -/
private def checkEdge (mod u v : Name) : IO Unit := do
  let file := FilePath.mk ".lake/build/lib/lean" / ((mod.toString.replace "." "/") ++ ".olean")
  let data ← readFull file
  for ci in data.constants do
    if ci.name == u && !ci.isUnsafe && !ci.isPartial then
      if let some proof := ci.value? true then
        if proof.getUsedConstants.contains v then
          IO.println s!"{u} → {v}"
          return
  throw (IO.userError s!"Missing dependency: {u} → {v} in {file}")

/-- Run with `lake env lean --run TraceLinear.lean` after `lake build Main`. -/
def main : IO Unit := do
  let bounds := `New.Reduction.OneSidedBound
  let star := `New.Reduction.MainInequality
  checkEdge `Main `riemannHypothesis `New.grh
  checkEdge bounds `New.grh `New.eventually_primeRemainder_le_mul_rpow
  checkEdge bounds `New.eventually_primeRemainder_le_mul_rpow
    `New.eventually_primeRemainder_natCast_le
  checkEdge bounds `New.eventually_primeRemainder_natCast_le `New.Data.primeRemainder_le
  checkEdge bounds `New.Data.primeRemainder_le `New.Data.primeRemainder_le_log_square
  checkEdge bounds `New.Data.primeRemainder_le_log_square `New.star_inequality_linear
  checkEdge star `New.star_inequality_linear `New.CovolumeComparison.weightedRemainder_le_nine_mul
  checkEdge star `New.star_inequality_linear `New.Data.enough_forms
  checkEdge star `New.star_inequality_linear `New.Data.exists_le_finrank_at_scale
