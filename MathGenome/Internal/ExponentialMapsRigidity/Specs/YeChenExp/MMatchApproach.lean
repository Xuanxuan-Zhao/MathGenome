import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MMatchLifts
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Hyperbolic

open Filter Set
open scoped ENNReal

namespace Specs.YeChenExp.MMatchApproach

open Base (unitDisk)
open LAut (toPlaneMap)
open Limits (freeFilter)
open MImages (sourceImage)

/-- The nonidentity matching lifts have arbitrarily small hyperbolic
displacement of the center of the common source disk. -/
def source_matching_approach_type : Prop :=
  ∀ c μ Γ U r m H w, MMatchData.MatchingHypotheses c μ Γ U r m H w →
    ∃ G₀ : ℂ → ℂ,
      TendstoLocallyUniformlyOn (fun n => sourceImage c r H n 0) G₀
        (freeFilter U) unitDisk ∧
      G₀ 0 = w ∧
      ∀ ε : ℝ≥0∞, 0 < ε →
        ∃ k T, MMatchLifts.IsMatchingLift c μ U r H w G₀ k T ∧ T ≠ 1 ∧
          Geometry.hyperbolicDistance unitDisk (toPlaneMap T 0) 0 < ε

end Specs.YeChenExp.MMatchApproach
