import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.WeakAnalysis.Qcdefs

open MeasureTheory TopologicalSpace

noncomputable section

namespace YeChenII.ClWeakboundSpec

open DiskSpec QcSpec

/-- A distributional Cauchy–Riemann derivative bounded against the integral norm
of tests has a representative bounded almost everywhere by the same constant. -/
def weakDbar_of_test_bound : Prop :=
  ∀ (a : ℂ) (r : ℝ) (V : ℂ → ℂ) (B : ℝ),
    ContinuousOn V (disk a r) → 0 ≤ B →
    (∀ φ : PlaneTest ⟨disk a r, Metric.isOpen_ball⟩ ℂ,
      ‖planeTestPairing (disk a r) V (planeDbar φ)‖ ≤
        B * ∫ z in disk a r, ‖φ z‖ ∂planeArea) →
    ∃ g : ℂ → ℂ, HasWeakDbar (disk a r) V g ∧
      ∀ᵐ z ∂(planeArea.restrict (disk a r)), ‖g z‖ ≤ B

end YeChenII.ClWeakboundSpec
