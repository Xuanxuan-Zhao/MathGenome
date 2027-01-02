import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.KyFan

namespace IndexGeometry.AN10.DixmierAdd.Spec
open LogIdeal.Spec
universe u

def sandwich : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A B : H →L[ℂ] H), IsCompactOperator A → IsCompactOperator B →
    A.IsPositive → B.IsPositive → ∀ N : ℕ,
    partialSum (A+B) N ≤ partialSum A N + partialSum B N ∧
    partialSum A N + partialSum B N ≤ partialSum (A+B) (2*N)

/-- A function represented on the ambient space, with domain of all laws restricted
to the logarithmic ideal. The sequence witness specifies the formula pointwise. -/
def extension : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ω : BoundedSequence →ₗ[ℂ] ℂ), IsGeneralizedLimit ω →
    ∃ F : (H →L[ℂ] H) → ℂ,
      (∀ A B, MemLogIdeal A → MemLogIdeal B → MemLogIdeal (A+B) ∧ F (A+B) = F A + F B) ∧
      (∀ (z : ℂ) A, MemLogIdeal A → MemLogIdeal (z • A) ∧ F (z • A) = z * F A) ∧
      (∀ A, MemLogIdeal A → A.IsPositive →
        (F A).im = 0 ∧ 0 ≤ (F A).re ∧
        ∃ a : BoundedSequence, (∀ n, a n = (normalizedSum A n : ℂ)) ∧ F A = ω a) ∧
      ∀ A, MemLogIdeal A → ‖F A‖ ≤ 4 * logNorm A

end IndexGeometry.AN10.DixmierAdd.Spec
