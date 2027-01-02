import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.D02_01
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.CantorAdd
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.CantorType

namespace PC2D1.FND04.Cantor
open Arithmetic PABase FiniteRecords CantorCompare Ordinal

private theorem bitOne (b : Bool) : 1 = b.toNat ↔ b = true := by
  cases b <;> decide

theorem presentation : Spec.presentation := by
  intro a c ha hc ρ
  letI := standard
  constructor
  · change sat ρ (at1 a (v 1) (succ Arithmetic.zero)) ↔ _
    rw [at1, PARecordExist.subSat]
    refine (ha.2.2.1 _).trans ?_
    exact bitOne (Cantor.valid (ρ 1))
  · change sat ρ (at2 c (v 1) (v 2) (succ Arithmetic.zero)) ↔ _
    rw [at2, PARecordExist.subSat]
    refine (hc.2.2.1 _).trans ?_
    exact bitOne (less (ρ 1) (ρ 2))

theorem effectiveTerms : Spec.effectiveTerms :=
  ⟨Pack.packPR, Pack.decodePR, Pack.bounds, Pack.decode,
   Pack.payloadPR, Pack.unique, Pack.projectionsPR, Pack.project,
   effective, stable, Cantor.zero, cell, reject, terms, size, lex,
   CantorAdd.addition, presentation, orderType, towers,
   omega0_opow_epsilon 0, fun _ h => epsilon_zero_le_of_omega0_opow_le h.le⟩

end PC2D1.FND04.Cantor
