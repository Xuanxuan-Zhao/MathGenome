import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.CompactPrimitive
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.D02_02
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Equicontinuity
open Set Filter MeasureTheory
open scoped Topology Interval
namespace FourVolumes.EQ02
universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a b s t : ℝ} {v : ℝ → E}

private lemma segment (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    Ι s t ⊆ Icc a b :=
  uIoc_subset_uIcc.trans (ordConnected_Icc.uIcc_subset hs ht)

omit [NormedSpace ℝ E] in
private lemma onSegment (hv : IntegrableOn v (Icc a b) volume)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) : IntervalIntegrable v volume s t :=
  intervalIntegrable_iff.mpr (hv.mono_set (segment hs ht))

private lemma primitiveCont (hv : IntegrableOn v (Icc a b) volume)
    (hs : s ∈ Icc a b) : Continuous (fun t : Icc a b => ∫ r in s..t.val, v r) := by
  have eq := uIcc_of_le (hs.1.trans hs.2)
  have h := intervalIntegral.continuousOn_primitive_interval'
    (show IntegrableOn v (uIcc a b) volume by rwa [eq]).intervalIntegrable
    (show s ∈ uIcc a b by rwa [eq])
  rw [eq] at h
  exact h.domRestrict

private lemma segmentBound (hv : IntegrableOn v (Icc a b) volume)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    ‖∫ r in s..t, v r‖ ≤ ∫ r in Icc a b, ‖v r‖ := by
  refine intervalIntegral.norm_integral_le_integral_norm_uIoc.trans
    (setIntegral_mono_set hv.norm (Eventually.of_forall fun r => norm_nonneg _) ?_)
  exact Eventually.of_forall fun _ => @segment a b s t hs ht _

theorem compactPrimitive : compactPrimitiveType.{u} := by
  intro E _ _ _ a b s ρ ξ f m hs hf hm hb hn hρ S
  have hpos : 0 ≤ ρ := (integral_nonneg_of_ae hn).trans hρ.le
  let c := ContinuousMap.const (Icc a b) ξ
  have eqS : S = {x : C(Icc a b, E) | x ⟨s, hs⟩ = ξ} ∩ Metric.closedBall c ρ := by
    ext x
    change (_ ∧ _) ↔ (_ ∧ dist x c ≤ ρ)
    rw [ContinuousMap.dist_le hpos]
    rfl
  refine ⟨⟨c, rfl, fun _ => Metric.mem_closedBall_self hpos⟩, ?_, ?_, ?_, ?_⟩
  · rw [eqS]
    apply IsClosed.inter _ Metric.isClosed_closedBall
    exact isClosed_eq (show Continuous (fun x : C(Icc a b, E) => x ⟨s, hs⟩) by fun_prop) continuous_const
  · intro x hx y hy p q hp hq hpq
    constructor
    · change p • x ⟨s, hs⟩ + q • y ⟨s, hs⟩ = ξ
      rw [hx.1, hy.1, ← add_smul, hpq, one_smul]
    · exact fun t => convex_closedBall ξ ρ (hx.2 t) (hy.2 t) hp hq hpq
  · rw [eqS]
    exact Metric.isBounded_closedBall.subset inter_subset_right
  let X (x : S) (r : ℝ) := if h : r ∈ Icc a b then x.val ⟨r, h⟩ else ξ
  have xc (x : S) : ContinuousOn (X x) (Icc a b) := by
    rw [continuousOn_iff_continuous_domRestrict]
    convert x.val.continuous using 1
    ext t
    exact dite_eq_left t.property
  have xb (x : S) : GraphIn (Icc a b ×ˢ Metric.closedBall ξ ρ) (Icc a b) (X x) := by
    intro t ht
    exact ⟨ht, by simpa only [X, dite_eq_left ht] using x.property.2 ⟨t, ht⟩⟩
  let V (x : S) (r : ℝ) := f r (X x r)
  have sub := D02_02.cylinder measurableSet_Icc hf
  have vi (x : S) : IntegrableOn (V x) (Icc a b) volume :=
    (sub _ (xc x) (xb x)).1
  have vb (x : S) : ∀ᵐ r ∂volume.restrict (Icc a b), ‖V x r‖ ≤ m r := by
    filter_upwards [hb, ae_restrict_mem measurableSet_Icc] with r hr hr'
    exact hr _ (xb x r hr').2
  let P (x : S) : C(Icc a b, E) :=
    ⟨fun t => ξ + ∫ r in s..t.val, V x r, continuous_const.add (primitiveCont (vi x) hs)⟩
  have maps (x : S) : P x ∈ S := by
    constructor
    · change ξ + (∫ r in s..s, V x r) = ξ
      simp
    intro t
    change dist (ξ + ∫ r in s..t.val, V x r) ξ ≤ ρ
    rw [dist_eq_norm, add_sub_cancel_left]
    exact (segmentBound (vi x) hs t.property).trans
      ((integral_mono_ae (vi x).norm hm (vb x)).trans hρ.le)
  let T (x : S) : S := ⟨P x, maps x⟩
  refine ⟨T, ?_, fun _ _ => rfl, ?_⟩
  · apply continuous_iff_seqContinuous.mpr
    intro y x hy
    have hu : TendstoUniformlyOn (fun n => X (y n)) (X x) atTop (Icc a b) := by
      apply Metric.tendstoUniformlyOn_iff.mpr
      intro ε hε
      filter_upwards [Metric.tendsto_nhds.mp hy ε hε] with n hn'
      intro t ht
      simp only [X, dite_eq_left ht]
      rw [dist_comm]
      exact (ContinuousMap.dist_apply_le_dist _).trans_lt hn'
    have hl := (sub _ (xc x) (xb x)).2 _ (fun n => xc (y n)) (fun n => xb (y n)) hu
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hl.eventually (gt_mem_nhds hε)] with n hn'
    have hi : IntegrableOn (fun r => V (y n) r - V x r) (Icc a b) volume :=
      (vi (y n)).sub (vi x)
    change dist (P (y n)) (P x) < ε
    refine lt_of_le_of_lt ((ContinuousMap.dist_le
      (show 0 ≤ ∫ r in Icc a b, ‖V (y n) r - V x r‖ from
        integral_nonneg fun _ => norm_nonneg _)).mpr ?_) hn'
    intro t
    change dist (ξ + ∫ r in s..t.val, V (y n) r) (ξ + ∫ r in s..t.val, V x r) ≤ _
    rw [dist_add_left, dist_eq_norm, ← intervalIntegral.integral_sub
      (onSegment (vi (y n)) hs t.property) (onSegment (vi x) hs t.property)]
    exact segmentBound hi hs t.property
  · let := FiniteDimensional.proper_real E
    let e := (ContinuousMap.isometryEquivBoundedOfCompact (Icc a b) E).toHomeomorph
    change IsCompact (closure (range P))
    rw [← e.isCompact_image, e.image_closure, ← Set.range_comp]
    refine BoundedContinuousFunction.arzela_ascoli _ (isCompact_closedBall ξ ρ) _ ?_ ?_
    · rintro _ t ⟨x, rfl⟩
      exact (maps x).2 t
    let M (t : Icc a b) := ∫ r in s..t.val, m r
    have mc : Continuous M := primitiveCont hm hs
    intro u
    apply Metric.equicontinuousAt_iff_right.mpr
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp (mc.tendsto u) ε hε] with t ht
    rintro ⟨_, x, rfl⟩
    change dist (ξ + ∫ r in s..u.val, V x r) (ξ + ∫ r in s..t.val, V x r) < ε
    rw [dist_add_left, dist_eq_norm, intervalIntegral.integral_interval_sub_left
      (onSegment (vi x) hs u.property) (onSegment (vi x) hs t.property)]
    rw [dist_comm, Real.dist_eq] at ht
    unfold M at ht
    rw [intervalIntegral.integral_interval_sub_left
      (onSegment hm hs u.property) (onSegment hm hs t.property)] at ht
    exact lt_of_le_of_lt (intervalIntegral.norm_integral_le_abs_of_norm_le
      (ae_restrict_of_ae_restrict_of_subset (segment t.property u.property) (vb x))
      (onSegment hm t.property u.property)) ht

end FourVolumes.EQ02
