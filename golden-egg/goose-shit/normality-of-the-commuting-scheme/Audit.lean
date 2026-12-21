import Commuting
import Lean.Util.CollectAxioms

/-!
Run with `lake env lean Audit.lean`. Audit *all* constants emitted by
the library, including private and auxiliary declarations. Unexpected
axioms cause this file to fail. Explicit theorem hypotheses remain
hypotheses and must be examined separately.
-/

open Lean in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut own : Array Name := #[]
  let mut modules := 0
  let mut theorems := 0
  for n in env.header.moduleNames, data in env.header.moduleData do
    if (`Commuting).isPrefixOf n then
      modules := modules + 1
      for ci in data.constants do
        if let .thmInfo _ := ci then theorems := theorems + 1
        own := own.push ci.name
  if modules = 0 || theorems = 0 then throwError "No project theorems found"
  let (_, s) := ((own.forM CollectAxioms.collect).run env).run {}
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  for n in s.axioms do
    unless allowed.contains n do throwError "Unexpected axiom: {n}"
  logInfo m!"Checked {modules} project modules, {own.size} declarations ({theorems} theorem constants)."
  logInfo m!"Transitive axiom dependencies: {s.axioms.toList}."

/- Representative endpoints. The scan above also covers every
   definition and internal lemma in all project modules. -/
#print axioms Commuting.V2.main
#print axioms Commuting.V2.normality
#print axioms Commuting.V2.proposition
#print axioms Commuting.V2.duality
#print axioms Commuting.V2.self_duality
#print axioms Commuting.V2.Tag0GEW.pairing
#print axioms Commuting.V2.Orientation.wedgeIso
#print axioms Commuting.V2.SectionModel.Gi453.direct
#print axioms Commuting.V2.SectionModel.Gi453.equationTwo
#print axioms Commuting.V2.retraction
#print axioms Commuting.Inner.origin_of_trace
