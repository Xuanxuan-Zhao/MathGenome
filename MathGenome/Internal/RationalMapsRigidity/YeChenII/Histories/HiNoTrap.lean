import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiNoTrap
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Julia
import Batteries.Tactic.OpenPrivate

namespace YeChenII

open Set Function HiNoTrapSpec

open private mem_fatou_of_omits_infinite open_infinite from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Julia
open private mem_fatouSet_iff normalOn_fatouSet normal_iterateFamily_of_power
  iterate_continuous from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.JuliaExist

/-- On an open subset of a proper closed invariant set for a positive power,
the multiples omit the open complement. Normality passes to all residues. -/
private theorem normalOn_of_trapped {d m : ℕ} (f : Rat d) (hm : 0 < m)
    {U C : Set S} (hU : IsOpen U) (hC : IsClosed C) (hproper : C ≠ univ)
    (hUC : U ⊆ C) (hmap : MapsTo (ratIterate f m) C C) :
    NormalOn U (iterateFamily f) := by
  obtain ⟨g, hg⟩ := rat_iterate f m
  have hstep : MapsTo g.val C C := hg.symm ▸ hmap
  have homit := open_infinite hC.isOpen_compl (nonempty_compl.mpr hproper)
  have hFatou : U ⊆ fatouSet g :=
    mem_fatou_of_omits_infinite g hU homit
      (fun n y hy h => h (hstep.iterate n (hUC hy)))
  have hnormal := NormalOn.mono (normalOn_fatouSet g) hU hFatou
  exact normal_iterateFamily_of_power hm hg hnormal

/-- A compactly contained trapping image can be adjoined to a compact
neighborhood of the marked point to obtain a closed invariant set. -/
private theorem noTrap_of_compact_image {d m : ℕ} (f : Rat d) (hm : 0 < m)
    {x : S} (hJ : x ∈ juliaSet f) {U K : Set S} (hU : IsOpen U) (hxU : x ∈ U)
    (hproper : U ≠ univ) (hK : IsCompact K) (hKU : K ⊆ U)
    (hmap : MapsTo (ratIterate f m) U K) : False := by
  obtain ⟨L, hL, hxL, hLU⟩ := exists_compact_subset hU hxU
  have hCU : K ∪ L ⊆ U := union_subset hKU hLU
  have hCproper : K ∪ L ≠ univ := by
    intro h
    exact hproper (eq_univ_of_univ_subset (h ▸ hCU))
  have hn := normalOn_of_trapped f hm isOpen_interior (hK.union hL).isClosed hCproper
    (interior_subset.trans subset_union_right)
    (fun _ hy => subset_union_left (hmap (hCU hy)))
  exact hJ (mem_fatouSet_iff.mpr ⟨interior L, hxL, hn⟩)

theorem noTrap_sphericalBall : noTrap_sphericalBall_type := by
  intro d f _ m hm x hJ r hr hproper hmap
  obtain ⟨metric, htop, hdist, _⟩ := sphericalMetric
  have hc : Continuous (DiskSpec.sphericalDist x) := by
    have hcontinuous : @Continuous S ℝ metric.toUniformSpace.toTopologicalSpace _
        (DiskSpec.sphericalDist x) := by
      let _ : MetricSpace S := metric
      let _ : TopologicalSpace S := metric.toUniformSpace.toTopologicalSpace
      have h : @Continuous S ℝ metric.toUniformSpace.toTopologicalSpace _
          (fun y => @dist S metric.toDist x y) :=
        (continuous_const (y := x)).dist continuous_id
      simpa only [hdist] using h
    exact (congrArg (fun t => @Continuous S ℝ t _ (DiskSpec.sphericalDist x)) htop).mp
      hcontinuous
  have hU : IsOpen (DiskSpec.sphericalDisk x r) := isOpen_lt hc continuous_const
  have hC : IsClosed {y : S | DiskSpec.sphericalDist x y ≤ r} :=
    isClosed_le hc continuous_const
  have hUC : DiskSpec.sphericalDisk x r ⊆ {y : S | DiskSpec.sphericalDist x y ≤ r} :=
    fun y hy => (show DiskSpec.sphericalDist x y < r from hy).le
  have hn := normalOn_of_trapped f hm hU hC hproper hUC (hmap.mono_right hUC)
  have hx : x ∈ DiskSpec.sphericalDisk x r := by
    let _ : MetricSpace S := metric
    change DiskSpec.sphericalDist x x < r
    rwa [← hdist, dist_self]
  exact hJ (mem_fatouSet_iff.mpr ⟨_, hx, hn⟩)

private theorem chartSource_ne_univ {e : OpenPartialHomeomorph S ℂ} {x : S}
    (hx : x ∈ e.source) : e.source ≠ univ := by
  intro h
  have hc : IsCompact e.target := by
    rw [← e.image_source_eq_target]
    exact (h.symm ▸ isCompact_univ).image_of_continuousOn e.continuousOn
  have he : e.target = univ :=
    (show IsClopen e.target from ⟨hc.isClosed, e.open_target⟩).eq_univ
      ⟨e x, e.map_source hx⟩
  exact noncompact_univ ℂ (he ▸ hc)

private theorem chartDisk_ne_univ {e : OpenPartialHomeomorph S ℂ} {x : S} {r : ℝ}
    (hx : x ∈ e.source) (hB : Metric.ball (e x) r ⊆ e.target) :
    e.symm '' Metric.ball (e x) r ≠ univ := by
  intro h
  have hsub : e.symm '' Metric.ball (e x) r ⊆ e.source := by
    rintro y ⟨z, hz, rfl⟩
    exact e.map_target (hB hz)
  exact chartSource_ne_univ hx (eq_univ_of_univ_subset (h ▸ hsub))

theorem noTrap_chartDisk : noTrap_chartDisk_type := by
  intro d f _ m hm x hJ e hx r hr hB htrap
  obtain ⟨K, hK, hKB, hmap⟩ := htrap
  have hxU : x ∈ e.symm '' Metric.ball (e x) r :=
    ⟨e x, Metric.mem_ball_self hr, e.left_inv hx⟩
  exact noTrap_of_compact_image f hm hJ
    (e.isOpen_image_symm_of_subset_target Metric.isOpen_ball hB) hxU
    (chartDisk_ne_univ hx hB)
    (hK.image_of_continuousOn (e.continuousOn_symm.mono (hKB.trans hB)))
    (image_mono hKB) hmap

theorem noTrap_closedChartDisk : noTrap_closedChartDisk_type := by
  intro d f _ m hm x hJ e hx r hr hC htrap
  have hB : Metric.ball (e x) r ⊆ e.target := Metric.ball_subset_closedBall.trans hC
  have hxU : x ∈ e.symm '' Metric.ball (e x) r :=
    ⟨e x, Metric.mem_ball_self hr, e.left_inv hx⟩
  have hclosedImage : IsCompact (e.symm '' Metric.closedBall (e x) r) :=
    (isCompact_closedBall _ _).image_of_continuousOn (e.continuousOn_symm.mono hC)
  have himage := hclosedImage.image (iterate_continuous f m)
  apply noTrap_of_compact_image f hm hJ
    (e.isOpen_image_symm_of_subset_target Metric.isOpen_ball hB) hxU
    (chartDisk_ne_univ hx hB) himage htrap.image_subset
  intro y hy
  exact mem_image_of_mem _ (image_mono Metric.ball_subset_closedBall hy)

end YeChenII
