import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Geometry.ChargeRegular
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

noncomputable section

open Set Filter MeasureTheory
open scoped Topology
open YeChenII.DiskSpec (S sphericalArea)
open YeChenII.EnergySpec YeChenII.SuperlevelsSpec YeChenII.ChargeRegularSpec
open YeChenII.GreenSpec (SphereHarmonicOn)

namespace YeChenII.ChargeLimitSpec

def greenAboveHeight_L1_type : Prop :=
  ∀ (U : Set S) (x : S) (M : ℝ), HasBoundaryVanishingGreen U x → 0 ≤ M →
    Integrable (greenAboveHeight U x M) sphericalArea ∧
    Tendsto (fun t : ℝ => ∫ y, ‖greenAboveHeight U x t y - greenAboveHeight U x M y‖
        ∂sphericalArea)
      (𝓝[Set.Ioi M] M) (𝓝 0)

def greenHarmonicMeasure_limit_type : Prop :=
  ∀ (U : Set S) (x : S) (M : ℝ), HasBoundaryVanishingGreen U x → 0 ≤ M →
    IsGreenHarmonicMeasure U x M (greenHarmonicMeasure U x M) ∧
    (∃! μ : Measure S, IsGreenHarmonicMeasure U x M μ) ∧
    greenHarmonicMeasure U x M = harmonicMeasure (greenSuperlevel U x M) x ∧
    ∀ h : C(S, ℝ),
      Tendsto (fun t : ℝ => ∫ y, h y ∂greenHarmonicMeasure U x t)
        (𝓝[Set.Ioi M \ greenCriticalHeights U x] M)
        (𝓝 (∫ y, h y ∂greenHarmonicMeasure U x M))

def greenHarmonicMeasure_submean_type : Prop :=
  ∀ (U : Set S) (x : S) (M : ℝ), HasBoundaryVanishingGreen U x → 0 ≤ M →
    ∀ h : S → ℝ, ContinuousOn h (closure (greenSuperlevel U x M)) →
      SphereSubharmonicOn (greenSuperlevel U x M) h →
      h x ≤ ∫ y, h y ∂greenHarmonicMeasure U x M

def greenHarmonicMeasure_average_type : Prop :=
  ∀ (U : Set S) (x : S) (M : ℝ), HasBoundaryVanishingGreen U x → 0 ≤ M →
    ∀ h : S → ℝ, ContinuousOn h (closure (greenSuperlevel U x M)) →
      SphereHarmonicOn (greenSuperlevel U x M) h →
      (∫ y, h y ∂greenHarmonicMeasure U x M) = h x

end YeChenII.ChargeLimitSpec
