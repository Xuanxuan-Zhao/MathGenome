import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.MonotoneNets

namespace IndexGeometry.AN10.LocalCoefficient.Spec
open IndexGeometry.AN10.Star.Spec IndexGeometry.AN10.C05.Spec
open scoped ComplexOrder InnerProductSpace
universe u

/-- Local vector coefficient in the proof of AN-10, Normal positive functionals. -/
def localCoefficient : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : StarSubalgebra ℂ (Operator H)), isVonNeumann H M →
    ∀ φ : M →L[ℂ] ℂ, (∀ x : M, 0 ≤ φ (star x * x)) →
    ∀ p : M, IsStarProjection p → p ≠ 0 →
    ∃ q : M, IsStarProjection q ∧ q ≠ 0 ∧ (q.val ≤ p.val) ∧
      ∃ ξ η : H, ∀ x : M, φ (x * q) = ⟪η, x.val ξ⟫_ℂ

end IndexGeometry.AN10.LocalCoefficient.Spec
