import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.InnerRotation
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Limitdefs

open Filter Set

namespace YeChenII.DiskRotationSpec

/-- The circle log-mean bound forces a univalent compact-open limit of normalized
disk self-maps to be a rotation. The convergence filter can be the ordinary
sequence filter, a free ultrafilter, or a joint filter. -/
def diskRotation_type : Prop :=
  ∀ {ι : Type*} (l : Filter ι) [l.NeBot] (L : ι → ℂ → ℂ) (L₀ : ℂ → ℂ) (M : ℝ),
    (∀ n, DiskSpec.HolomorphicOn DiskSpec.unitDisk (L n)) →
    (∀ n, MapsTo (L n) DiskSpec.unitDisk DiskSpec.unitDisk) →
    (∀ n, L n 0 = 0) →
    (∀ n (r : ℝ), 0 < r → r < 1 →
      Real.circleAverage (fun z => Real.log ((1 - ‖L n z‖ ^ 2) / (1 - r ^ 2))) 0 r ≤ M) →
    LimitSpec.TendstoLocallyUniformlyOn l dist (fun _ => DiskSpec.unitDisk) L
      DiskSpec.unitDisk L₀ →
    DiskSpec.UnivalentOn DiskSpec.unitDisk L₀ →
    ∃ c : ℂ, ‖c‖ = 1 ∧ EqOn L₀ (fun z => c * z) DiskSpec.unitDisk

end YeChenII.DiskRotationSpec
