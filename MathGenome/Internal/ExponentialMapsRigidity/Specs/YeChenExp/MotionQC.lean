import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MotionExtension
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MotionAtInfinity

open MeasureTheory Metric Set

namespace Specs.YeChenExp.MotionQC

open Base WeakData MotionExtension

/-- The analytic distortion inequality in local complex coordinates of a sphere
homeomorphism, with the same bound in every pair of charts. -/
def HasAnalyticDistortion (E : Sphere ≃ₜ Sphere) (k : ℝ) : Prop :=
  ∀ (c d : SphereChart) (x : ℂ), x ∈ chartMapDomain E c d →
    ∃ r > (0 : ℝ), ball x r ⊆ chartMapDomain E c d ∧
      ∃ dx dy : ℂ → ℂ,
        HasWeakGradientOn (ball x r) (chartMap E c d) dx dy ∧
        ∀ᵐ z ∂planeArea.restrict (ball x r),
          ‖wirtingerBar (dx z) (dy z)‖ ≤ k * ‖wirtinger (dx z) (dy z)‖

abbrev HasAnalyticDistortion_type := (Sphere ≃ₜ Sphere) → ℝ → Prop

/-- Each extended slice preserves orientation and is analytically quasiconformal.
The distortion constants can be chosen uniformly on compact parameter sets. -/
def motion_quasiconformal_type : Prop :=
  ∀ (a : ℂ) (r : ℝ) (param₀ : ℂ) (h H : ℂ → ℂ → ℂ),
    let U := ball a r
    param₀ ∈ U → IsMotionExtension U param₀ h H →
    ∀ C : Set ℂ, IsCompact C → C ⊆ U →
      ∃ K : ℝ, 1 ≤ K ∧
        let k := (K - 1) / (K + 1)
        k < 1 ∧ ∀ param ∈ C,
          ∃ e : ℂ ≃ₜ ℂ,
            (∀ z, e z = H param z) ∧
            OrientationPreserving e.onePointCongr ∧
            HasAnalyticDistortion e.onePointCongr k ∧
            ∃ dx dy : ℂ → ℂ, HasWeakGradientOn univ (H param) dx dy ∧
              ∀ᵐ z ∂planeArea,
                ‖wirtingerBar (dx z) (dy z)‖ ≤ k * ‖wirtinger (dx z) (dy z)‖

end Specs.YeChenExp.MotionQC
