import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.DensityStages

namespace PC2D1.FND05.Density
open TrueStages StageApprox Oracle

/-- Each higher priority P has only finitely many positions on the true chain. -/
def finiteHigher (S B : Approx) (D : Set ℕ) (i : ℕ) : Prop :=
  ∀ j < i, ∃ b : ℕ, ∀ t, t ∈ chain S D → ∀ y, marked S (k S B) t j y → pos t j y ≤ b

def expectedN : Prop :=
  ∀ S T B D C A, Presentation S D → Presentation T C → Presentation B A →
    Stages S T B → ¬ turingLE C D → ∀ i, finiteHigher S B D i →
    (∃ n, ∀ s > n, s ∈ chain S D →
      (∀ t ≥ s, ∀ x < restraint S T B s i, x ∈ B t ↔ x ∈ B s) ∧
      (∀ x < restraint S T B s i, x ∈ A ↔ x ∈ B s) ∧
      ∀ x < ell S T B s i, characteristic (T s) x ∈ phi i (Oracle.join A D) x ∧
        stage i (testN S B s) x s ∈ finish i (full (Oracle.join A D)) x) ∧
    (∃ l, ∀ s, s ∈ chain S D → ell S T B s i ≤ l) ∧
    (∃ r, ∀ s, s ∈ chain S D → restraint S T B s i ≤ r)

end PC2D1.FND05.Density
