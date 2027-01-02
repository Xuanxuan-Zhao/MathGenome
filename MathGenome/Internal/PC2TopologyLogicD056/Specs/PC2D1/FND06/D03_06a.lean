import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C05_05

namespace PC2D1.FND06.D03_06a
open FND05 Lightface KBOrder Oracle C05_05

/-- Restriction to the accessible elements of the field. -/
def wfPart (K : Code) : Code :=
  let D := {i | i ∈ K.dom ∧ Acc K.rel i}
  ⟨D, fun i j => i ∈ D ∧ j ∈ D ∧ K.rel i j⟩

def Expected.kleeneOrder : Prop :=
  ∀ z : Base, ∃ K : Code, turingLE (name K) (oracle z) ∧ linear K ∧ K ∉ WO ∧
    (∃ h : wfPart K ∈ WO, orderType (wfPart K) h = omegaOne z) ∧
    ∀ f ∈ HYP z, ¬ ∀ n : ℕ, K.rel (f (n+1)) (f n)

end PC2D1.FND06.D03_06a
