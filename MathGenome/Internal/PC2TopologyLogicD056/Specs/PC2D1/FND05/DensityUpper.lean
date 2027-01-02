import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.DensityStages

namespace PC2D1.FND05.Density
open TrueStages StageApprox Oracle

def UpperExpected : Prop := ∀ (S T B : Approx) (D C A : Set ℕ),
  Presentation S D → Presentation T C → Presentation B A → Stages S T B →
  turingLE A (Oracle.join C D)

def StabilityExpected : Prop := ∀ (S T B : Approx) (D C A : Set ℕ),
  Presentation S D → Presentation T C → Presentation B A → Stages S T B →
  ∀ x t, x < t → t ∈ chain S D → (∀ y ≤ x, y ∈ T t ↔ y ∈ C) →
    (x ∈ A ↔ x ∈ B t) ∧ ∀ s > t, t ≤ parent S s ∧
      (∀ y ≤ x, y ∈ T s ↔ y ∈ T (parent S s)) ∧
      (∀ i y, marked S (k S B) s i y → pos s i y ≠ x) ∧
      ¬ permitted S T (k S B) (restraint S T B) s x

end PC2D1.FND05.Density
