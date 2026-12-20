import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.CompactLength
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.GlobalHyperbolicity
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.ArcRules
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.TimeCharts
import Mathlib.MeasureTheory.Integral.DominatedConvergence

set_option autoImplicit false

namespace Geo0702.Causal

open SmoothManifolds.AtlasData SmoothManifolds.ModelData SmoothManifolds.TangentData
open P202.CurveData (speed)
open P202.MetricData (RiemannianMetric)
open P202.Geometry.SmoothMetrics (tangentNorm_nonneg)
open Specs.Geo0702.Causal.Conventions
open Specs.Geo0702.Causal.CompactLength
open Set Filter MeasureTheory
open scoped BigOperators Interval

universe u

/-- A bound on integrals between points of a parameter set also bounds its
contribution, by continuity of the primitive at its infimum and supremum. -/
private theorem setIntegral_le_of_subintervals
    {f : ℝ → ℝ} {a b C : ℝ} {J : Set ℝ}
    (hab : a ≤ b) (hf : IntervalIntegrable f volume a b) (hn : ∀ t, 0 ≤ f t)
    (hJ : J ⊆ Icc a b) (hC : 0 ≤ C)
    (hbound : ∀ l ∈ J, ∀ r ∈ J, l ≤ r → (∫ t in l..r, f t) ≤ C) :
    (∫ t in J, f t) ≤ C := by
  rcases J.eq_empty_or_nonempty with rfl | hne
  · simpa using hC
  have hlo : BddBelow J := bddBelow_Icc.mono hJ
  have hhi : BddAbove J := bddAbove_Icc.mono hJ
  have hclos : closure J ⊆ Icc a b := closure_minimal hJ isClosed_Icc
  have hl : sInf J ∈ closure J := csInf_mem_closure hne hlo
  have hr : sSup J ∈ closure J := csSup_mem_closure hne hhi
  have hlr : sInf J ≤ sSup J := csInf_le_csSup hne hlo hhi
  let F : ℝ → ℝ := fun x => ∫ t in a..x, f t
  have hF : ContinuousOn F (Icc a b) := by
    simpa [uIcc_of_le hab] using
      (intervalIntegral.continuousOn_primitive_interval' hf (left_mem_uIcc : a ∈ [[a, b]]))
  have hf₁ (x : ℝ) (hx : x ∈ Icc a b) : IntervalIntegrable f volume a x :=
    hf.mono_set (by simpa [uIcc_of_le hab, uIcc_of_le hx.1] using
      (Icc_subset_Icc le_rfl hx.2 : Icc a x ⊆ Icc a b))
  have hdiff (l r : ℝ) (hl' : l ∈ Icc a b) (hr' : r ∈ Icc a b) :
      F r - F l = ∫ t in l..r, f t :=
    intervalIntegral.integral_interval_sub_left (hf₁ r hr') (hf₁ l hl')
  have hinner (l : ℝ) (hl' : l ∈ J) (r : ℝ) (hr' : r ∈ J) : F r - F l ≤ C := by
    rw [hdiff l r (hJ hl') (hJ hr')]
    rcases le_total l r with h | h
    · exact hbound l hl' r hr' h
    · rw [intervalIntegral.integral_symm]
      exact (neg_nonpos.mpr (intervalIntegral.integral_nonneg h (fun t _ => hn t))).trans hC
  have hright (l : ℝ) (hl' : l ∈ J) : F (sSup J) - F l ≤ C :=
    le_on_closure (hinner l hl') ((hF.mono hclos).sub continuousOn_const)
      continuousOn_const hr
  have hend : F (sSup J) - F (sInf J) ≤ C :=
    le_on_closure hright (continuousOn_const.sub (hF.mono hclos)) continuousOn_const hl
  rw [hdiff _ _ (hclos hl) (hclos hr)] at hend
  have hint : IntegrableOn f (Icc (sInf J) (sSup J)) volume := by
    have hh := hf.mono_set (by
      rw [uIcc_of_le hlr, uIcc_of_le hab]
      exact Icc_subset_Icc (hclos hl).1 (hclos hr).2)
    exact hh.1.congr_set_ae Ioc_ae_eq_Icc.symm
  calc
    (∫ t in J, f t) ≤ ∫ t in Icc (sInf J) (sSup J), f t :=
      setIntegral_mono_set hint (ae_of_all _ hn)
        (Eventually.of_forall (subset_Icc_csInf_csSup hlo hhi))
    _ = ∫ t in sInf J..sSup J, f t := by
      rw [intervalIntegral.integral_of_le hlr, integral_Icc_eq_integral_Ioc]
    _ ≤ C := hend

private theorem setIntegral_le_sum_cover
    {ι : Type*} (s : Finset ι) {f : ℝ → ℝ} {A : Set ℝ} (J : ι → Set ℝ)
    (hf : IntegrableOn f A volume) (hn : ∀ t, 0 ≤ f t)
    (hJA : ∀ i ∈ s, J i ⊆ A) (hcover : A ⊆ ⋃ i ∈ s, J i) :
    (∫ t in A, f t) ≤ ∑ i ∈ s, ∫ t in J i, f t := by
  have hμ : volume.restrict A ≤ ∑ i ∈ s, volume.restrict (J i) := by
    refine Measure.le_iff.2 fun T hT => ?_
    rw [Measure.restrict_apply hT, Measure.finsetSum_apply]
    calc
      volume (T ∩ A) ≤ volume (⋃ i ∈ s, T ∩ J i) := by
        apply measure_mono
        rw [← inter_iUnion₂]
        exact inter_subset_inter_right T hcover
      _ ≤ ∑ i ∈ s, volume (T ∩ J i) := measure_biUnion_finset_le _ _
      _ = ∑ i ∈ s, volume.restrict (J i) T := by
        simp only [Measure.restrict_apply hT]
  have hi (i : ι) (his : i ∈ s) : Integrable f (volume.restrict (J i)) :=
    hf.mono_set (hJA i his)
  rw [← integral_finsetSum_measure hi]
  exact integral_mono_measure hμ (ae_of_all _ hn) (integrable_finsetSum_measure.2 hi)

variable {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}

private theorem exists_length_neighborhood (X : Spacetime S) (hX : StronglyCausal X)
    (h : RiemannianMetric S) (p : M) :
    ∃ (W : Set M) (C : ℝ), IsOpen W ∧ p ∈ W ∧ 0 ≤ C ∧
      ∀ (c : ℝ → M) (a b : ℝ), IsFutureCausalOn X.timeOrientation c a b →
        (∫ t in Icc a b ∩ c ⁻¹' W, speed h c t) ≤ C := by
  obtain ⟨e, he, hp, _, hbounded, B, hB, hcone⟩ :=
    TimeCharts.existsTimeChart X.timeOrientation h p
  obtain ⟨W, hW, hpW, hWe⟩ := hX p e.source e.open_source hp
  obtain ⟨R, hR, hnorm⟩ := hbounded.exists_pos_norm_le
  refine ⟨W, 2 * R / B, hW.1, hpW, div_nonneg (by positivity) hB.le, ?_⟩
  intro c a b hc
  have hint := (speeds_intervalIntegrable hc.1 hc.2.1).1 h
  have hn (t : ℝ) : 0 ≤ speed h c t := tangentNorm_nonneg h _ _
  apply setIntegral_le_of_subintervals hc.1 hint hn inter_subset_left
    (div_nonneg (by positivity) hB.le)
  intro l hl r hr hlr
  -- Causal convexity keeps the entire subarc between two visits in the chart.
  have hsub := causal_restrict hc hl.1.1 hlr hr.1.2
  have hmap : MapsTo c (Icc l r) e.source :=
    fun t ht => hWe (hW.2 l r c hsub hl.2 hr.2 ht)
  let i : Fin n := ⟨0, lt_of_lt_of_le (by decide : 0 < 2) X.metric.dimension⟩
  have hcoord (q : M) (hq : q ∈ W) : |(e q).val i| ≤ R :=
    (norm_le_pi_norm (e q).val i).trans (hnorm _ ⟨q, hWe hq, rfl⟩)
  have hdiff : (e (c r)).val i - (e (c l)).val i ≤ 2 * R := by
    linarith [(abs_le.mp (hcoord (c r) hr.2)).2, (abs_le.mp (hcoord (c l) hl.2)).1]
  have hinc := (time_chart_increase h e he hB hcone hsub hmap l r le_rfl hlr le_rfl).1
  apply (le_div_iff₀ hB).2
  rw [mul_comm]
  exact hinc.trans hdiff

/-- A single finite auxiliary length bound works for all future causal arcs in
a fixed compact set of a strongly causal spacetime. -/
theorem compactLengthBound : CompactLengthBound.{u} := by
  intro n M _ S X hX h K hK
  classical
  rcases K.eq_empty_or_nonempty with rfl | _
  · refine ⟨0, le_rfl, fun c a b hc hmap => ?_⟩
    exact (hmap (left_mem_Icc.mpr hc.1)).elim
  choose W C hOpen hmem hC hlocal using exists_length_neighborhood X hX h
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover W hOpen
    (fun p _ => mem_iUnion.mpr ⟨p, hmem p⟩)
  refine ⟨∑ p ∈ s, C p, Finset.sum_nonneg (fun p _ => hC p), ?_⟩
  intro c a b hc hmap
  let J (p : M) := Icc a b ∩ c ⁻¹' W p
  have hcover : Icc a b ⊆ ⋃ p ∈ s, J p := by
    intro t ht
    obtain ⟨p, hps, hp⟩ := mem_iUnion₂.mp (hs (hmap ht))
    exact mem_iUnion₂.mpr ⟨p, hps, ht, hp⟩
  have hf := (speeds_intervalIntegrable hc.1 hc.2.1).1 h
  have hi : IntegrableOn (speed h c) (Icc a b) volume :=
    hf.1.congr_set_ae Ioc_ae_eq_Icc.symm
  rw [intervalIntegral.integral_of_le hc.1, ← integral_Icc_eq_integral_Ioc]
  exact (setIntegral_le_sum_cover s J hi (fun t => tangentNorm_nonneg h _ _)
    (fun _ _ => inter_subset_left) hcover).trans
      (Finset.sum_le_sum (fun p _ => hlocal p c a b hc))

end Geo0702.Causal
