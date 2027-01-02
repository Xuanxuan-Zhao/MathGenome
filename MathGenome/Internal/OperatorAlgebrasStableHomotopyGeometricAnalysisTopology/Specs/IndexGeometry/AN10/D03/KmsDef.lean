import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.C03.States
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.C05.Topologies
import Mathlib.Analysis.Calculus.FDeriv.Basic

namespace IndexGeometry.AN10.D03.Spec
open IndexGeometry.AN10.Star.Spec
universe u

private theorem normClosed (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : StarSubalgebra ℂ (Operator H)) (hM : C05.Spec.isVonNeumann H M) :
    IsClosed (M : Set (Operator H)) := by
  have hc : @Continuous (Operator H) (Operator H) inferInstance (C05.Spec.wot H) id := by
    apply continuous_induced_rng.mpr
    apply continuous_pi
    intro p
    exact continuous_const.inner (continuous_id.clm_apply continuous_const)
  exact @IsClosed.preimage _ _ _ (C05.Spec.wot H) id hc _ hM

def IsWOTGroupType := ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : StarSubalgebra ℂ (Operator H)), (ℝ → M ≃⋆ₐ[ℂ] M) → Prop

def IsWOTGroup : IsWOTGroupType.{u} := fun H _ _ _ M α =>
  (∀ x : M, α 0 x = x) ∧
  (∀ (s t : ℝ) (x : M), α (s + t) x = α s (α t x)) ∧
  ∀ x : M, @Continuous ℝ (Operator H) inferInstance (C05.Spec.wot H)
    (fun t => (α t x : Operator H))

def IsUpperKMSType := ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : StarSubalgebra ℂ (Operator H)), C05.Spec.isVonNeumann H M →
    (M →L[ℂ] ℂ) → (ℝ → M ≃⋆ₐ[ℂ] M) → Prop

/-- AN-10 Definition 9.5. With positive parameters assigned to the lower strip,
the upper boundary at t + i corresponds to inverse temperature −1. -/
def IsUpperKMS : IsUpperKMSType.{u} := fun H _ _ _ M hM φ α =>
  letI : IsClosed (M : Set (Operator H)) := normClosed H M hM
  C03.States.Spec.IsState M φ ∧ IsWOTGroup H M α ∧
  ∀ x y : M, ∃ f : ℂ → ℂ,
    (∃ C : ℝ, ∀ z : ℂ, 0 ≤ z.im → z.im ≤ 1 → ‖f z‖ ≤ C) ∧
    ContinuousOn f {z : ℂ | 0 ≤ z.im ∧ z.im ≤ 1} ∧
    DifferentiableOn ℂ f {z : ℂ | 0 < z.im ∧ z.im < 1} ∧
    ∀ t : ℝ, f (t : ℂ) = φ (α t x * y) ∧ f ((t : ℂ) + Complex.I) = φ (y * α t x)

end IndexGeometry.AN10.D03.Spec
