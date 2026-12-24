import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Disk
import Mathlib.MeasureTheory.Integral.CircleAverage

namespace YeChenII.InnerRotationSpec

open Filter Set
open scoped Topology

/-- A univalent holomorphic disk self-map fixing zero is a rotation if its
circle averages of squared modulus tend to one from inside the unit disk. -/
def innerRotation_type : Prop :=
  ∀ f : ℂ → ℂ, DiskSpec.UnivalentOn DiskSpec.unitDisk f →
    MapsTo f DiskSpec.unitDisk DiskSpec.unitDisk → f 0 = 0 →
    Tendsto (fun r => Real.circleAverage (fun z => ‖f z‖ ^ 2) 0 r)
      (𝓝[<] (1 : ℝ)) (𝓝 1) →
    ∃ c : ℂ, ‖c‖ = 1 ∧ EqOn f (fun z => c * z) DiskSpec.unitDisk

end YeChenII.InnerRotationSpec
