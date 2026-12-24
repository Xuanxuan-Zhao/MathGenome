import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Disk
import Mathlib.MeasureTheory.Integral.CircleAverage

namespace YeChenII.HiInnerDiskSpec

open Set Filter MeasureTheory
open scoped Topology

abbrev HasInnerBoundaryValues_type := (ℂ → ℂ) → Prop

/-- For almost every angle, one unit-modulus limit works in every fixed
Stolz approach region within the disk. -/
def HasInnerBoundaryValues : HasInnerBoundaryValues_type := fun f =>
  ∀ᵐ θ ∂(volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))),
    ∃ w : ℂ, ‖w‖ = 1 ∧ ∀ K : ℝ, 1 < K →
      Tendsto f
        (𝓝[{z ∈ DiskSpec.unitDisk |
          dist z (circleMap 0 1 θ) ≤ K * (1 - ‖z‖)}] (circleMap 0 1 θ))
        (𝓝 w)

def innerDisk_dense_type : Prop :=
  ∀ f : ℂ → ℂ, DiskSpec.HolomorphicOn DiskSpec.unitDisk f →
    MapsTo f DiskSpec.unitDisk DiskSpec.unitDisk → HasInnerBoundaryValues f →
    DiskSpec.unitDisk ⊆ closure (f '' DiskSpec.unitDisk)

def innerDisk_automorphism_type : Prop :=
  ∀ f : ℂ → ℂ, DiskSpec.UnivalentOn DiskSpec.unitDisk f →
    MapsTo f DiskSpec.unitDisk DiskSpec.unitDisk → HasInnerBoundaryValues f →
    D12Complex.IsBiholomorphism DiskSpec.unitDisk DiskSpec.unitDisk f

end YeChenII.HiInnerDiskSpec
