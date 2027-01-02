import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.TraceInterval

namespace IndexGeometry.AN10.C06.Spec
open Star.Spec Projections.Spec
open scoped ComplexOrder
universe u

/-- Expanded on the concrete subalgebra, with the positivity and normalization
of C03.States and the cyclic identity of TraceData. -/
def tracial {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : StarSubalgebra ℂ (Operator H)} (φ : M →L[ℂ] ℂ) : Prop :=
  (∀ x : M, 0 ≤ φ (star x * x)) ∧ ‖φ‖ = 1 ∧ ∀ x y : M, φ (x * y) = φ (y * x)

def dimension : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : StarSubalgebra ℂ (Operator H)), isFactor H M →
    (∀ r, ¬ isMinimal H M r) →
    ∀ τ : M →L[ℂ] ℂ, tracial τ → (∀ x : M, τ (star x * x) = 0 → x = 0) →
    C05.Spec.isNormalFunctional H M τ.toLinearMap →
    (∀ p q : M, isProjection H M p.val → isProjection H M q.val →
      (subequivalent H M p.val q.val ↔ τ p ≤ τ q) ∧
      (equivalent H M p.val q.val ↔ τ p = τ q)) ∧
    (∀ p : M, isProjection H M p.val →
      ∀ t : ℝ, 0 ≤ t → t ≤ (τ p).re →
      ∃ q : M, subprojection H M q.val p.val ∧ τ q = (t : ℂ)) ∧
    (∀ σ : M →L[ℂ] ℂ, tracial σ → σ = τ) ∧ isTypeII₁Factor H M

end IndexGeometry.AN10.C06.Spec
