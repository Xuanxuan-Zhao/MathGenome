import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Branching.DiskWeight
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Branching.DiskRotation

open Filter Set

namespace YeChenII.EnDiskareaSpec

open DiskSpec (S sphereFinite finiteChart unitDisk UnivalentOn)
open CoverdefsSpec (IsPointedDiskCover)
open BranchdefsSpec (IsProperAnalyticBoundaryMap weightedRamification)

/-- The circle log-mean estimate for the normalized lift of a proper branched
map to the disk. -/
def enDiskareaMean_type : Prop :=
  ∀ {V : Set S} {p : S → S} {x : S} {π : ℂ → S} {M : ℝ},
    IsProperAnalyticBoundaryMap V (sphereFinite '' unitDisk) p →
    p x = sphereFinite 0 →
    (weightedRamification V p x : EReal) ≤ (M : EReal) →
    IsPointedDiskCover V x π →
    let L : ℂ → ℂ := finiteChart ∘ p ∘ π
    ∀ r : ℝ, 0 < r → r < 1 →
      Real.circleAverage (fun z => Real.log ((1 - ‖L z‖ ^ 2) / (1 - r ^ 2))) 0 r ≤ M

/-- A univalent locally uniform limit of normalized lifts with a common
ramification bound is a rotation. The sequence statement uses `l = atTop`
on the natural numbers. -/
def enDiskareaRotation_type : Prop :=
  ∀ {ι : Type*} (l : Filter ι) [l.NeBot] {M : ℝ}
    {V : ι → Set S} {p : ι → S → S} {x : ι → S} {π : ι → ℂ → S}
    {L₀ : ℂ → ℂ},
    (∀ i, IsProperAnalyticBoundaryMap (V i) (sphereFinite '' unitDisk) (p i)) →
    (∀ i, p i (x i) = sphereFinite 0) →
    (∀ i, (weightedRamification (V i) (p i) (x i) : EReal) ≤ (M : EReal)) →
    (∀ i, IsPointedDiskCover (V i) (x i) (π i)) →
    LimitSpec.TendstoLocallyUniformlyOn l dist (fun _ => unitDisk)
      (fun i => finiteChart ∘ p i ∘ π i) unitDisk L₀ →
    UnivalentOn unitDisk L₀ →
    ∃ c : ℂ, ‖c‖ = 1 ∧ EqOn L₀ (fun z => c * z) unitDisk

end YeChenII.EnDiskareaSpec
