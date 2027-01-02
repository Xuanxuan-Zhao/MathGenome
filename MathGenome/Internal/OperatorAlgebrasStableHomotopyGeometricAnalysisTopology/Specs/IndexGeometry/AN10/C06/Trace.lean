import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.TraceData

namespace IndexGeometry.AN10.C06.Trace.Spec
open Star.Spec TraceData.Spec
open scoped ENNReal ComplexOrder
universe u

def IsFiniteTraceType := ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] (M : StarSubalgebra ℂ (Operator H)), (Cone M → ℝ≥0∞) → Prop

/-- A trace finite at the identity, without any normalization or normality requirement. -/
def IsFiniteTrace : IsFiniteTraceType.{u} := fun {_} _ _ _ M τ =>
  IsTrace M τ ∧ τ ⟨1, zero_le_one⟩ < ⊤

def FiniteExtension : Prop :=
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : StarSubalgebra ℂ (Operator H)) (τ : Cone M → ℝ≥0∞),
    IsFiniteTrace M τ →
    (∀ h : M, IsSelfAdjoint h → ∃ a b : Cone M, h = a.val - b.val) ∧
    ∃ f : M →L[ℂ] ℂ,
      (∀ a : Cone M, τ a < ⊤ ∧ f a.val = ((τ a).toReal : ℂ) ∧ 0 ≤ f a.val) ∧
      (∀ a b : Cone M, f (a.val - b.val) = ((τ a).toReal : ℂ) - ((τ b).toReal : ℂ)) ∧
      ‖f‖ = (τ ⟨1, zero_le_one⟩).toReal ∧
      (∀ x : M, ‖f x‖ ≤ (τ ⟨1, zero_le_one⟩).toReal * ‖x‖) ∧
      ∀ x y : M, f (x * y) = f (y * x)

end IndexGeometry.AN10.C06.Trace.Spec
