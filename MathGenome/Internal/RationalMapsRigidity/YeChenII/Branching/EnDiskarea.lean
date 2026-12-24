import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Branching.EnDiskarea
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Branching.DiskWeight
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Branching.DiskRotation
import Batteries.Tactic.OpenPrivate

open Set Metric

namespace YeChenII

open DiskSpec (S finiteChart sphereFinite unitDisk)
open CoverdefsSpec (IsPointedDiskCover)
open BranchdefsSpec (IsProperAnalyticBoundaryMap)
open DiskWeightSpec EnDiskareaSpec
open LiftSpec (HolomorphicCover)

open private disk_lift_order finite_maps_disk from MathGenome.Internal.RationalMapsRigidity.YeChenII.Branching.DiskWeight
open private cover_mapsTo from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Radius

/-- The uniform circle log-mean estimate in Lemma 4.2. -/
theorem enDiskareaMean : enDiskareaMean_type := by
  intro V p x π M hp hx hM hπ
  obtain ⟨h, hh, hregular, hmajorant, hzero, hmean⟩ := diskWeight hp hx hM hπ
  dsimp only
  intro r hr h₁
  refine le_trans (le_of_eq ?_) (hmean r hr h₁)
  apply Real.circleAverage_congr_sphere
  intro z hz
  have hz_norm := mem_sphere_zero_iff_norm.mp hz
  rw [abs_of_pos hr] at hz_norm
  simp only [diskLogWeight, hz_norm]

private theorem normalizedLift {V : Set S} {p : S → S} {x : S} {π : ℂ → S}
    (hp : IsProperAnalyticBoundaryMap V (sphereFinite '' unitDisk) p)
    (hx : p x = sphereFinite 0) (hπ : IsPointedDiskCover V x π) :
    let L : ℂ → ℂ := finiteChart ∘ p ∘ π
    DiskSpec.HolomorphicOn unitDisk L ∧ MapsTo L unitDisk unitDisk ∧ L 0 = 0 := by
  have hcover : HolomorphicCover (E := .plane) (B := .sphere) unitDisk V π := by
    have h := hπ.2.1
    rw [hp.1.2.1.isPreconnected.connectedComponentIn hπ.1] at h
    exact h
  obtain ⟨hmap, _⟩ := hp.2.2.2.1
  refine ⟨⟨isOpen_ball, fun z hz => (disk_lift_order hp hcover hz).1.differentiableAt⟩,
    fun z hz => finite_maps_disk (hmap (cover_mapsTo hcover hz)), ?_⟩
  change finiteChart (p (π 0)) = 0
  rw [hπ.2.2, hx]
  rfl

/-- The limit conclusion of Lemma 4.2, with the same weight bound at every index. -/
theorem enDiskareaRotation : enDiskareaRotation_type := by
  intro ι l hl M V p x π L₀ hp hx hM hπ hlim hu
  have hnormalized i := normalizedLift (hp i) (hx i) (hπ i)
  exact diskRotation l (fun i => finiteChart ∘ p i ∘ π i) L₀ M
    (fun i => (hnormalized i).1)
    (fun i => (hnormalized i).2.1)
    (fun i => (hnormalized i).2.2)
    (fun i => enDiskareaMean (hp i) (hx i) (hM i) (hπ i))
    hlim hu

end YeChenII
