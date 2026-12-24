import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtIsometries

open Filter

namespace YeChenII.LatNearestSpec

open RtTwoSpec (fixedReturnFilter returnDenominator TwoReturnConvergence)
open RtIsometriesSpec (NearestReturnData NearestReturnHypotheses)
open LimitSpec (FreeUltrafilter ScaleIsLittleO)

/-- The closest earlier positive return in the maximal univalence chart. -/
def latNearest_type : Prop :=
  ∀ (A : NearestReturnData) (u : Option FreeUltrafilter) (s : ℝ),
    NearestReturnHypotheses A (fixedReturnFilter u) s →
    ScaleIsLittleO (fixedReturnFilter u) A.step A.radius ∧
    Tendsto (fun n => returnDenominator (A.h n) (A.k n)) (fixedReturnFilter u) atTop ∧
    TwoReturnConvergence (fixedReturnFilter u) (fun _ => A.f.val) A.h A.k A.p

end YeChenII.LatNearestSpec
