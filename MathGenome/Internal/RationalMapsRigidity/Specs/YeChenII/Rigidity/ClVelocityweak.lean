import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClVelocity
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.WeakAnalysis.Qcdefs

open MeasureTheory
noncomputable section

namespace YeChenII.ClVelocityweakSpec

open DiskSpec CoefficientSpec QcSpec ClSectionSpec ClVelocitySpec

/-- The distributional Cauchy–Riemann derivative of the velocity of a
whole-sphere holomorphic motion is an essentially bounded Beltrami differential. -/
def motionVelocity_dbar_type : Prop :=
  ∀ {r : ℝ} {h : ℂ → S → S}, DiskMotion r h →
    ∃ ν : SphereCoefficient Set.univ,
      HasSphereVectorDbar Set.univ (sectionVectorField (motionVelocity h)) ν ∧
      ∃ B : ℝ, 0 ≤ B ∧
        ∀ᵐ p ∂sphericalArea, ‖ν p‖ ≤ B

end YeChenII.ClVelocityweakSpec
