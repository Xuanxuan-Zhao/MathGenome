import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.Levels
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiTwoDefs
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.EnRepellers
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.EnLayers
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Ram
import Batteries.Tactic.OpenPrivate

noncomputable section

open Set Function MeasureTheory
open scoped ENNReal

namespace YeChenII

open private sphericalSpace sphericalSpace_dist from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Normal
open private sphericalDist_le_half_pi from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.SphereMetric
open private boundary_eq_infDist boundary_le_dist boundary_pos from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Thickness
open private null_iff from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.EnRepellers

attribute [local instance] sphericalSpace

private theorem ofReal_sphericalDiam_le_ediam (U : Set S) :
    ENNReal.ofReal (sphericalDiam U) ≤ Metric.ediam U := by
  by_cases h : Metric.ediam U = ⊤
  · rw [h]
    exact le_top
  rw [ENNReal.ofReal_le_iff_le_toReal h]
  apply Real.sSup_le _ ENNReal.toReal_nonneg
  rintro a ⟨x, hx, y, hy, rfl⟩
  have hxy := Metric.edist_le_ediam_of_mem hx hy
  rw [edist_dist, sphericalSpace_dist] at hxy
  exact (ENNReal.ofReal_le_iff_le_toReal h).mp hxy

private theorem hasZeroSphericalLength_of_null {H : Set S}
    (hH : RepellerCodesSpec.SphericalLengthZero H) : HasZeroSphericalLength H := by
  classical
  have hnull := null_iff.mp hH
  rw [Measure.hausdorffMeasure_apply] at hnull
  have hterm (U : Set S) :
      (⨆ _ : U.Nonempty, Metric.ediam U ^ (1 : ℝ)) = Metric.ediam U := by
    rcases U.eq_empty_or_nonempty with rfl | hU
    · simp
    · simp [hU]
  simp only [hterm] at hnull
  intro ε hε
  have hsmall :
      (⨅ (U : ℕ → Set S) (_ : H ⊆ ⋃ n, U n) (_ : ∀ n, Metric.ediam (U n) ≤ ε),
        ∑' n, Metric.ediam (U n)) < ε := by
    apply lt_of_le_of_lt _ hε
    rw [← hnull]
    exact le_iSup_of_le ε (le_iSup_of_le hε le_rfl)
  simp only [iInf_lt_iff] at hsmall
  obtain ⟨U, hcover, hdiam, hsum⟩ := hsmall
  exact ⟨U, hcover, fun n => (ofReal_sphericalDiam_le_ediam (U n)).trans (hdiam n),
    (ENNReal.tsum_le_tsum fun n => ofReal_sphericalDiam_le_ediam (U n)).trans_lt hsum⟩

theorem exists_twoLevelSystem : LevelsSpec.exists_twoLevelSystem_type := by
  classical
  intro d f hd xStar
  obtain ⟨C, hC, _⟩ := rat_total_ramification hd f
  have hfinite : (insert xStar (criticalSet univ f.val)).Finite := by
    have heq : (C : Set S) = criticalSet univ f.val := Set.ext hC
    rw [← heq]
    exact C.finite_toSet.insert xStar
  let E := insert xStar (criticalSet univ f.val)
  obtain ⟨H₀, h₀ne, h₀c, h₀J, h₀p, h₀null, h₀inv, _, h₀avoid, _⟩ :=
    Geometry.EnRepellers.enRepellers f hd ∅ isCompact_empty
      ((juliaSet_nonempty f hd).empty_ssubset) (mapsTo_empty _ _) E hfinite
  obtain ⟨H₁, h₁ne, _, h₁J, h₁p, h₁null, h₁inv, hdis, h₁avoid, _⟩ :=
    Geometry.EnRepellers.enRepellers f hd H₀ h₀c h₀J
      (fun x hx => h₀inv ▸ mem_image_of_mem f.val hx) E hfinite
  have hlevel (H : Set S) (hne : H.Nonempty) (hJ : H ⊂ juliaSet f)
      (hp : IsUniformlyPerfect {H}) (hnull : RepellerCodesSpec.SphericalLengthZero H)
      (hinv : f.val '' H = H) : IsLevelComplement f H := by
    refine ⟨hd, hne, hJ, hp, ?_, hasZeroSphericalLength_of_null hnull⟩
    change (f.val^[1]) '' H = H
    simpa only [iterate_one] using hinv
  let H : Fin 2 → Set S := ![H₀, H₁]
  refine ⟨H, hdis.symm, fun i => ?_⟩
  fin_cases i
  · exact ⟨hlevel H₀ h₀ne h₀J h₀p h₀null h₀inv, h₀avoid⟩
  · exact ⟨hlevel H₁ h₁ne h₁J h₁p h₁null h₁inv, h₁avoid⟩

private theorem level_compl_nonempty {d : ℕ} {f : Rat d} {H : Set S}
    (hH : IsLevelComplement f H) (j : ℕ) : (levelDomain f H j)ᶜ.Nonempty := by
  obtain ⟨a, ha⟩ := hH.2.1
  have hinv : MapsTo f.val H H := by
    intro x hx
    have himg := mem_image_of_mem (ratIterate f 1) hx
    rw [hH.2.2.2.2.1] at himg
    change (f.val^[1]) x ∈ H at himg
    simpa only [iterate_one] using himg
  rw [levelDomain, compl_compl]
  exact ⟨a, hinv.iterate j ha⟩

private theorem levelRadius_pos_and_bounded {d : ℕ} (f : Rat d) (H : Set S)
    (hH : IsLevelComplement f H) :
    (∀ j z, z ∈ levelDomain f H j → 0 < levelRadius f H j z) ∧
    (∃ B : ℝ, 0 < B ∧ ∀ j z, levelRadius f H j z ≤ B) := by
  obtain ⟨_, l, h, hl, hh, hthick⟩ := (levelLayers f H hH).1
  refine ⟨?_, Real.pi / 2 / l, div_pos (half_pos Real.pi_pos) hl, ?_⟩
  · intro j z hz
    obtain ⟨ho, hcompare⟩ := hthick _ (mem_range_self j)
    have hδ := boundary_pos ho (level_compl_nonempty hH j) hz
    exact pos_of_mul_pos_right (hδ.trans_le (hcompare z hz).2) hh.le
  · intro j z
    by_cases hz : z ∈ levelDomain f H j
    · obtain ⟨a, ha⟩ := level_compl_nonempty hH j
      have hδ := (boundary_le_dist (x := z) ha).trans (sphericalDist_le_half_pi z a)
      apply (le_div_iff₀ hl).mpr
      rw [mul_comm]
      exact ((hthick _ (mem_range_self j)).2 z hz).1.trans hδ
    · rw [levelRadius_eq_zero_of_not_mem f H j z hz]
      exact (div_pos (half_pos Real.pi_pos) hl).le

theorem maxLevelRadius_properties : LevelsSpec.maxLevelRadius_properties_type := by
  intro d f xStar H hH
  change IsTwoLevelSystem f xStar H at hH
  change (∀ (z : S) (j : ℕ), 0 < maxLevelRadius f H j z) ∧
    (∀ z : S, Antitone (fun j => maxLevelRadius f H j z)) ∧
    (∃ B : ℝ, 0 < B ∧ ∀ (z : S) (j : ℕ), maxLevelRadius f H j z ≤ B) ∧
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ,
      ∀ j ≥ N, ∀ z ∈ juliaSet f, maxLevelRadius f H j z < ε)
  obtain ⟨hpos₀, B₀, hB₀, hbound₀⟩ := levelRadius_pos_and_bounded f (H 0) (hH.2 0).1
  obtain ⟨hpos₁, B₁, hB₁, hbound₁⟩ := levelRadius_pos_and_bounded f (H 1) (hH.2 1).1
  obtain ⟨_, _, hanti₀, hzero₀, _⟩ := levelLayers f (H 0) (hH.2 0).1
  obtain ⟨_, _, hanti₁, hzero₁, _⟩ := levelLayers f (H 1) (hH.2 1).1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z j
    by_cases hz : z ∈ levelDomain f (H 0) j
    · exact (hpos₀ j z hz).trans_le (le_max_left _ _)
    · have hz₀ : ratIterate f j z ∈ H 0 := by simpa [levelDomain] using hz
      have hz₁ : z ∈ levelDomain f (H 1) j :=
        fun hm => (Set.disjoint_left.mp hH.1 hz₀) hm
      exact (hpos₁ j z hz₁).trans_le (le_max_right _ _)
  · exact fun z _ _ hij => max_le_max (hanti₀ z hij) (hanti₁ z hij)
  · refine ⟨max B₀ B₁, hB₀.trans_le (le_max_left _ _), fun z j => ?_⟩
    exact max_le_max (hbound₀ j z) (hbound₁ j z)
  · intro ε hε
    obtain ⟨N₀, hN₀⟩ := hzero₀ ε hε
    obtain ⟨N₁, hN₁⟩ := hzero₁ ε hε
    refine ⟨max N₀ N₁, fun j hj z hz => ?_⟩
    exact max_lt (hN₀ j ((le_max_left _ _).trans hj) z hz)
      (hN₁ j ((le_max_right _ _).trans hj) z hz)

private theorem sphericalDistToSet_eq_infDist (x : S) (T : Set S) :
    sphericalDistToSet x T = Metric.infDist x T := by
  have h := boundary_eq_infDist Tᶜ x
  change sphericalDistToSet x (Tᶜ)ᶜ = Metric.infDist x (Tᶜ)ᶜ at h
  simpa only [compl_compl] using h

theorem exists_twoLevelSeparation : LevelsSpec.exists_twoLevelSeparation_type := by
  intro d f xStar H hH
  change IsTwoLevelSystem f xStar H at hH
  have hne (i : Fin 2) : (H i).Nonempty := (hH.2 i).1.2.1
  have hc (i : Fin 2) : IsCompact (H i) := by
    obtain ⟨_, _, _, _, hp⟩ := (hH.2 i).1.2.2.2.1
    exact (hp (H i) rfl).1
  obtain ⟨a, ha, hmin⟩ := (hc 0).exists_isMinOn (hne 0)
    (Metric.continuous_infDist_pt (H 1)).continuousOn
  let D := Metric.infDist a (H 1)
  have hD : 0 < D :=
    ((hc 1).isClosed.notMem_iff_infDist_pos (hne 1)).mp (Set.disjoint_left.mp hH.1 ha)
  refine ⟨D / 4, by positivity, fun z j => ?_⟩
  let y := ratIterate f j z
  change ∃ i, 2 * (D / 4) ≤ sphericalDistToSet y (H i)
  simp only [sphericalDistToSet_eq_infDist]
  by_contra! hy
  obtain ⟨u, hu, hyu⟩ := (Metric.infDist_lt_iff (hne 0)).mp (hy 0)
  obtain ⟨v, hv, hyv⟩ := (Metric.infDist_lt_iff (hne 1)).mp (hy 1)
  have huv : D ≤ dist u v :=
    (hmin hu).trans (Metric.infDist_le_dist_of_mem hv)
  linarith [dist_triangle_left u v y]

end YeChenII
