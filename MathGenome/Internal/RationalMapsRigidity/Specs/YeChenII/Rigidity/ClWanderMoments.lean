import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.WeakAnalysis.Qcdefs

noncomputable section

namespace YeChenII.ClWanderMomentsSpec

open DiskSpec QcSpec MeasureTheory

/-- The holomorphic moments of the bounded distributional derivative vanish
under the stated boundary decay on the open unit disk. -/
def wander_moments_type : Prop :=
  ∀ {T ω : ℂ → ℂ},
    ContinuousOn T unitDisk →
    HasWeakDbar unitDisk T ω →
    MemLp ω ⊤ (planeArea.restrict unitDisk) →
    (∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ unitDisk,
      ‖T z‖ ≤ C * (1 - ‖z‖) * (1 + |Real.log (1 - ‖z‖)|)) →
    ∀ j : ℕ, (∫ z in unitDisk, ω z * z ^ j ∂planeArea) = 0

end YeChenII.ClWanderMomentsSpec
