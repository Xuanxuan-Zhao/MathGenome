import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.CrossMetric
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.GHMetric

open Set Metric GromovHausdorff
open scoped ENNReal

namespace Geo05

variable {X : Type*} {Y : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
  [MetricSpace Y] [CompactSpace Y] [Nonempty Y]

omit [Nonempty X] [Nonempty Y] in
private theorem distortion_ne_top (R : Set (X × Y)) : relationDistortion R ≠ ⊤ :=
  (relationDistortion_lt_top_of_bounded
    (isCompact_univ.isBounded.subset (subset_univ (Prod.fst '' R)))
    (isCompact_univ.isBounded.subset (subset_univ (Prod.snd '' R)))).ne

/-- An optimal realization gives a correspondence with distortion at most twice its distance. -/
theorem exists_correspondence_distortion_le :
    ∃ R : Set (X × Y), IsCorrespondence R ∧ relationDistortionReal R ≤ 2 * ghDist X Y := by
  obtain ⟨f, g, hf, hg, hd⟩ := ghDist_optimal_realization (X := X) (Y := Y)
  have hfc : IsCompact (range f) := isCompact_range hf.continuous
  have hgc : IsCompact (range g) := isCompact_range hg.continuous
  have hfin : hausdorffEDist (range f) (range g) ≠ ⊤ :=
    hausdorffEDist_ne_top_of_nonempty_of_bounded (range_nonempty f) (range_nonempty g)
      hfc.isBounded hgc.isBounded
  let R : Set (X × Y) := {p | dist (f p.1) (g p.2) ≤ ghDist X Y}
  refine ⟨R, ?_, ?_⟩
  · constructor
    · intro x
      obtain ⟨_, ⟨y, rfl⟩, hy⟩ := hgc.exists_infDist_eq_dist (range_nonempty g) (f x)
      refine ⟨y, ?_⟩
      change dist (f x) (g y) ≤ ghDist X Y
      rw [← hy, hd]
      exact infDist_le_hausdorffDist_of_mem (mem_range_self x) hfin
    · intro y
      obtain ⟨_, ⟨x, rfl⟩, hx⟩ := hfc.exists_infDist_eq_dist (range_nonempty f) (g y)
      refine ⟨x, ?_⟩
      change dist (f x) (g y) ≤ ghDist X Y
      rw [dist_comm, ← hx, hd, hausdorffDist_comm]
      exact infDist_le_hausdorffDist_of_mem (mem_range_self y)
        (by rwa [hausdorffEDist_comm])
  · have hgh : 0 ≤ ghDist X Y := hd.symm ▸ hausdorffDist_nonneg
    refine (relationDistortionReal_le_iff (distortion_ne_top R)
      (mul_nonneg zero_le_two hgh)).2 ?_
    intro p hp q hq
    rw [← hf.dist_eq p.1 q.1, ← hg.dist_eq p.2 q.2, ← Real.dist_eq]
    calc
      _ ≤ dist (f p.1) (g p.2) + dist (f q.1) (g q.2) := dist_dist_dist_le _ _ _ _
      _ ≤ ghDist X Y + ghDist X Y := add_le_add hp hq
      _ = 2 * ghDist X Y := (two_mul _).symm

/-- A correspondence bounds the Gromov–Hausdorff distance by half its distortion. -/
theorem ghDist_le_half_distortion {R : Set (X × Y)} (hR : IsCorrespondence R) :
    ghDist X Y ≤ relationDistortionReal R / 2 := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨y, hxy⟩ := hR.1 x
  have hne : R.Nonempty := ⟨(x, y), hxy⟩
  apply le_of_forall_gt_imp_ge_of_dense
  intro a ha
  have hnonneg : 0 ≤ relationDistortionReal R := ENNReal.toReal_nonneg
  have ha' : 0 < a := by linarith
  have hbound : relationDistortion R ≤ ENNReal.ofReal (2 * a) := by
    rw [← ofReal_relationDistortionReal (distortion_ne_top R)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  let : MetricSpace (X ⊕ Y) := crossMetric R a hne ha' hbound
  have hf : Isometry (Sum.inl : X → X ⊕ Y) := crossMetric_isometry_inl hne ha' hbound
  have hg : Isometry (Sum.inr : Y → X ⊕ Y) := crossMetric_isometry_inr hne ha' hbound
  refine (ghDist_le_realization hf hg).trans (hausdorffDist_le_of_mem_dist ha'.le ?_ ?_)
  · rintro _ ⟨x, rfl⟩
    obtain ⟨y, hxy⟩ := hR.1 x
    exact ⟨Sum.inr y, mem_range_self y, (crossMetric_dist_of_mem hne ha' hbound hxy).le⟩
  · rintro _ ⟨y, rfl⟩
    obtain ⟨x, hxy⟩ := hR.2 y
    refine ⟨Sum.inl x, mem_range_self x, ?_⟩
    rw [dist_comm, crossMetric_dist_of_mem hne ha' hbound hxy]

/-- The compact Gromov–Hausdorff distance is half the infimum of correspondence distortions. -/
theorem ghDist_eq_half_inf_distortion
    (X : Type*) (Y : Type*) [MetricSpace X] [CompactSpace X] [Nonempty X]
    [MetricSpace Y] [CompactSpace Y] [Nonempty Y] :
    ghDist X Y = (sInf {d : ℝ | ∃ R : Set (X × Y),
      IsCorrespondence R ∧ relationDistortionReal R = d}) / 2 := by
  let D : Set ℝ := {d | ∃ R : Set (X × Y), IsCorrespondence R ∧ relationDistortionReal R = d}
  obtain ⟨R, hR, hle⟩ := exists_correspondence_distortion_le (X := X) (Y := Y)
  have hmem : relationDistortionReal R ∈ D := ⟨R, hR, rfl⟩
  have hbdd : BddBelow D := ⟨0, by
    rintro _ ⟨S, _, rfl⟩
    exact ENNReal.toReal_nonneg⟩
  change ghDist X Y = sInf D / 2
  apply le_antisymm
  · apply (le_div_iff₀ zero_lt_two).2
    refine le_csInf ⟨_, hmem⟩ ?_
    rintro _ ⟨S, hS, rfl⟩
    exact (le_div_iff₀ zero_lt_two).1 (ghDist_le_half_distortion hS)
  · apply (div_le_iff₀ zero_lt_two).2
    exact (csInf_le hbdd hmem).trans (by simpa only [mul_comm] using hle)

end Geo05
