import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.DensityStages

namespace PC2D1.FND05.Density
open TrueStages StageApprox Oracle

def ExpectedP : Prop :=
  ∀ (S T B : Approx) (D C A : Set ℕ), Presentation S D → Presentation T C →
    Presentation B A → Stages S T B → ¬ turingLE C D →
    ∀ i : ℕ, (∃ b, ∀ s ∈ chain S D, ∀ j < i+1, restraint S T B s j ≤ b) →
      (∃ n, ∀ s ∈ chain S D, k S B s i ≤ n) ∧
      {p : ℕ × ℕ | p.1 ∈ chain S D ∧ marked S (k S B) p.1 i p.2}.Finite ∧
      {x | ∃ s ∈ chain S D, ∃ y, marked S (k S B) s i y ∧ x = pos s i y}.Finite

end PC2D1.FND05.Density
