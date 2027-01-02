import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.DixmierAdd

namespace IndexGeometry.AN10.Dixmier.Spec
open LogIdeal.Spec Filter Topology
universe u

def dixmier : Prop :=
  (∃ ω : BoundedSequence →ₗ[ℂ] ℂ, IsGeneralizedLimit ω) ∧
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
    MemLogIdeal (0 : H →L[ℂ] H) ∧
    (∀ A B : H →L[ℂ] H, MemLogIdeal A → MemLogIdeal B → MemLogIdeal (A+B)) ∧
    (∀ (z : ℂ) (A : H →L[ℂ] H), MemLogIdeal A → MemLogIdeal (z • A)) ∧
    (∀ A B : H →L[ℂ] H, MemLogIdeal A → MemLogIdeal (A*B) ∧ MemLogIdeal (B*A)) ∧
    ∀ ω : BoundedSequence →ₗ[ℂ] ℂ, IsGeneralizedLimit ω →
    ∃ F : (H →L[ℂ] H) → ℂ,
      (∀ A B, MemLogIdeal A → MemLogIdeal B → F (A+B) = F A + F B) ∧
      (∀ (z : ℂ) A, MemLogIdeal A → F (z • A) = z * F A) ∧
      (∀ A, MemLogIdeal A → A.IsPositive →
        (F A).im = 0 ∧ 0 ≤ (F A).re ∧
        ∃ a : BoundedSequence, (∀ n, a n = (normalizedSum A n : ℂ)) ∧ F A = ω a) ∧
      (∀ A, MemLogIdeal A → ‖F A‖ ≤ 4 * logNorm A) ∧
      (∀ A B, MemLogIdeal A → F (A*B) = F (B*A)) ∧
      (∀ s : TraceClass.S₁ H, MemLogIdeal (TraceClass.op s) ∧ F (TraceClass.op s) = 0) ∧
      ∀ A : H →L[ℂ] H, IsCompactOperator A → A.IsPositive → ∀ r : ℝ,
        Tendsto (normalizedSum A) atTop (𝓝 r) → MemLogIdeal A ∧ F A = (r : ℂ)

end IndexGeometry.AN10.Dixmier.Spec
