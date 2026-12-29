import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.SemigroupFacts
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.VolterraLocal
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section
open ExpandedFA ExpandedFA.Semigroups MeasureTheory Set Filter Topology
open scoped NNReal
namespace FourVolumes.EQ01.VolterraLocal

variable {𝕜 X Y : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
  {S : C0Semigroup 𝕜 X} {R : ℝ → Y →L[𝕜] X} {F : X → Y} {c γ : ℝ}
  {T : ℝ≥0}

omit [CompleteSpace Y] in
theorem Data.c_nonneg (h : Data S R F c γ) : 0 ≤ c := by
  simpa using (norm_nonneg _).trans (h.bound 1 ⟨zero_lt_one, le_rfl⟩)

theorem Data.majorant (h : Data S R F c γ) (T : ℝ≥0) :
    ∃ D : ℝ, ∀ r ∈ Ioc (0 : ℝ) (T : ℝ), ‖R r‖ ≤ c * r ^ (-γ) + D := by
  obtain ⟨M, hM, hm⟩ := SemigroupFacts.bounded_on_interval S T
  have hm0 : 0 ≤ M := by linarith
  have hc := h.c_nonneg
  refine ⟨M * ‖R 1‖, fun r hr => ?_⟩
  rcases le_total r 1 with h1 | h1
  · exact (h.bound r ⟨hr.1,h1⟩).trans (le_add_of_nonneg_right (by positivity))
  have hr0 := hr.1.le
  apply le_add_of_nonneg_of_le (by positivity)
  let t := (r - 1).toNNReal
  have ht : (t : ℝ) = r - 1 := Real.coe_toNNReal _ (by linarith)
  have htT : t ≤ T := NNReal.coe_le_coe.mp (by rw [ht]; linarith [hr.2])
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
  have he := h.compat t 1 zero_lt_one y
  rw [ht, sub_add_cancel] at he
  rw [← he, mul_assoc]
  exact ((S.operators t).le_opNorm _).trans
    (mul_le_mul (hm t htT) ((R 1).le_opNorm _) (norm_nonneg _) hm0)

theorem Data.action (h : Data S R F c γ) {g : ℝ → Y} (hg : Continuous g) (T : ℝ≥0) :
    ContinuousOn (fun r => R r (g r)) (Ioc 0 (T : ℝ)) := by
  obtain ⟨D,hD⟩ := h.majorant T
  intro r hr
  have hc : ContinuousAt (fun s : ℝ => c * s ^ (-γ) + D) r :=
    (continuousAt_const.mul (continuousAt_id.rpow_const (Or.inl hr.1.ne'))).add
      continuousAt_const
  have hz := hc.continuousWithinAt (s := Ioc 0 (T : ℝ))
  have hu : Tendsto (fun s => R s (g s - g r)) (𝓝[Ioc 0 (T : ℝ)] r) (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (eventually_mem_nhdsWithin.mono fun s hs =>
        ((R s).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hD s hs) (norm_nonneg _)))
    simpa using hz.tendsto.mul ((hg.continuousWithinAt (x := r)
      (s := Ioc 0 (T : ℝ))).sub (continuousWithinAt_const (b := g r))).norm.tendsto
  have hv := (h.strong (g r) r hr.1).mono (s := Ioc 0 (T : ℝ)) Ioc_subset_Ioi_self
  simpa [map_sub, ContinuousWithinAt] using hu.add hv.tendsto

private def integrand (R : ℝ → Y →L[𝕜] X) (F : X → Y) (u : Path T X)
    (t : Time T) (r : ℝ) := R r (F (extendPath u (t.val - r)))

omit [CompleteSpace Y] in
theorem Data.path_cont (h : Data S R F c γ) (u : Path T X) :
    Continuous (fun s => F (extendPath u s)) := by
  obtain ⟨L,hL⟩ := h.lip ‖u‖ (norm_nonneg _)
  apply hL.continuousOn.comp_continuous (u.continuous.comp continuous_projIcc)
  intro s
  rw [Metric.mem_closedBall, dist_zero_right]
  exact u.norm_coe_le_norm _

omit [CompleteSpace X] [CompleteSpace Y] in
private theorem term_eq (u : Path T X) (t : Time T) :
    letI : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
    term R F u t = ∫ r in (0 : ℝ)..t.val, integrand R F u t r := by
  let : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
  simpa only [integrand, sub_sub_cancel, sub_self, sub_zero, term] using
    intervalIntegral.integral_comp_sub_left (a := 0) (b := t.val) (integrand R F u t) t.val

theorem free_cont (S : C0Semigroup 𝕜 X) (x : X) (T : ℝ≥0) : Continuous (free S x T) :=
  (SemigroupFacts.strong_continuity S x).comp
    (continuous_real_toNNReal.comp continuous_subtype_val)

theorem finite_interval (h : Data S R F c γ) (T : ℝ≥0) (u : Path T X) (x : X) :
    (∀ t : Time T, IntervalIntegrable (fun s => R (t.val - s) (F (extendPath u s)))
      volume 0 t.val) ∧ Continuous (term R F u) ∧
    Continuous (fun t => free S x T t + term R F u t) := by
  let : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
  obtain ⟨D,hD⟩ := h.majorant T
  let v : Path T Y := ⟨fun t => F (extendPath u t), (h.path_cont u).comp continuous_subtype_val⟩
  have hv (s : ℝ) : ‖F (extendPath u s)‖ ≤ ‖v‖ := by
    let q := projIcc (0 : ℝ) (T : ℝ) T.2 s
    have hq := v.norm_coe_le_norm q
    change ‖F (u (projIcc (0 : ℝ) (T : ℝ) T.2 q.val))‖ ≤ ‖v‖ at hq
    exact le_trans (le_of_eq (congrArg (fun z => ‖F (u z)‖) (projIcc_val T.2 q).symm)) hq
  let m := fun r : ℝ => (c * r ^ (-γ) + D) * ‖v‖
  let μ := volume.restrict (Ioc 0 (T : ℝ))
  have hm : Integrable m μ := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le T.2).mp
    exact (((intervalIntegral.intervalIntegrable_rpow' (show -1 < -γ by linarith [h.lt])).const_mul c).add
      intervalIntegrable_const).mul_const _
  have hme (t : Time T) : AEStronglyMeasurable (integrand R F u t) μ :=
    (h.action ((h.path_cont u).comp (continuous_const.sub continuous_id)) T).aestronglyMeasurable
      measurableSet_Ioc
  have hb (t : Time T) : ∀ᵐ r ∂μ, ‖integrand R F u t r‖ ≤ m r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact ((R r).le_opNorm _).trans (mul_le_mul (hD r hr) (hv _) (norm_nonneg _)
      ((norm_nonneg _).trans (hD r hr)))
  refine ⟨?_, ?_⟩
  · intro t
    have hi : IntervalIntegrable (integrand R F u t) volume 0 t.val :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le t.property.1).mpr
        (IntegrableOn.mono_set (hm.mono' (hme t) (hb t)) (Ioc_subset_Ioc_right t.property.2))
    simpa only [integrand, sub_sub_cancel, sub_self, sub_zero] using (hi.comp_sub_left t.val).symm
  suffices hc : Continuous (term R F u) from ⟨hc, (free_cont S x T).add hc⟩
  let G := fun t : Time T => (Ioc 0 t.val).indicator (integrand R F u t)
  have he : term R F u = fun t => ∫ r, G t r ∂μ := by
    funext t
    rw [term_eq, intervalIntegral.integral_of_le t.property.1]
    unfold G μ
    rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.mpr (Ioc_subset_Ioc_right t.property.2)]
  rw [he, continuous_iff_continuousAt]
  intro t
  apply continuousAt_of_dominated (F := G) (Eventually.of_forall fun w =>
    (hme w).indicator measurableSet_Ioc) _ hm
  · filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae (show ∀ᵐ r : ℝ ∂volume, r ≠ t.val by simp [ae_iff])] with r hr hne
    rcases lt_or_gt_of_ne hne with hlt|hgt
    · have hc : Continuous (fun w : Time T => integrand R F u w r) :=
        (R r).continuous.comp ((h.path_cont u).comp (continuous_subtype_val.sub continuous_const))
      apply hc.continuousAt.congr
      filter_upwards [continuous_subtype_val.continuousAt.eventually (lt_mem_nhds hlt)] with w hw
      exact (indicator_of_mem (show r ∈ Ioc 0 w.val from ⟨hr.1, le_of_lt hw⟩) _).symm
    · apply (continuousAt_const (y := (0 : X))).congr
      filter_upwards [continuous_subtype_val.continuousAt.eventually (gt_mem_nhds hgt)] with w hw
      exact (indicator_of_notMem (show r ∉ Ioc 0 w.val from fun h' => not_le.mpr hw h'.2) _).symm
  · exact Eventually.of_forall fun w => (hb w).mono fun r hr =>
      (norm_indicator_le_norm_self _ _).trans hr

private theorem bound_integral (h : Data S R F c γ) (hT : T ≤ 1) (t : Time T)
    (g : ℝ → X) (b : ℝ) (hb : 0 ≤ b)
    (hg : ∀ r, ‖g r‖ ≤ ‖R r‖ * b) :
    letI : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
    ‖∫ r in (0 : ℝ)..t.val, g r‖ ≤ factor c b γ T := by
  let : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
  have hγ : -1 < -γ := by linarith [h.lt]
  have hp : 0 < 1 - γ := sub_pos.mpr h.lt
  have hc := h.c_nonneg
  have ht : t.val ≤ 1 := t.property.2.trans (by exact_mod_cast hT)
  apply le_trans (intervalIntegral.norm_integral_le_of_norm_le t.property.1 _
    ((intervalIntegral.intervalIntegrable_rpow' hγ).const_mul (c*b)))
  · rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl hγ),
      show -γ + 1 = 1 - γ by ring, Real.zero_rpow hp.ne', sub_zero, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow t.property.1 t.property.2 hp.le) (by positivity)) hp.le
  · exact Eventually.of_forall fun r hr => (hg r).trans
      ((mul_le_mul_of_nonneg_right (h.bound r ⟨hr.1, hr.2.trans ht⟩) hb).trans_eq
        (by ring))

theorem estimates (h : Data S R F c γ) (T : ℝ≥0) (hT : T ≤ 1) (a B : ℝ) (L : ℝ≥0)
    (hB : ∀ z ∈ Metric.closedBall (0 : X) a, ‖F z‖ ≤ B)
    (hL : LipschitzOnWith L F (Metric.closedBall 0 a))
    (u v : Path T X) (hu : ∀ t, ‖u t‖ ≤ a) (hv : ∀ t, ‖v t‖ ≤ a)
    (t : Time T) : ‖term R F u t‖ ≤ factor c B γ T ∧
      dist (term R F u t) (term R F v t) ≤ factor c L γ T * dist u v := by
  let : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
  have mem (w : Path T X) (hw : ∀ t, ‖w t‖ ≤ a) (s : ℝ) :
      extendPath w s ∈ Metric.closedBall (0 : X) a := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hw _
  have hi (w : Path T X) : IntervalIntegrable (integrand R F w t) volume 0 t.val := by
    unfold integrand
    simpa only [sub_self, sub_zero, sub_sub_cancel, integrand] using
      (((finite_interval h T w 0).1 t).comp_sub_left t.val).symm
  rw [term_eq, term_eq, dist_eq_norm, ← intervalIntegral.integral_sub (hi u) (hi v)]
  constructor
  · apply bound_integral h hT t _ _ ((norm_nonneg _).trans (hB _ (mem u hu 0)))
    exact fun r => ((R r).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hB _ (mem u hu _)) (norm_nonneg _))
  · rw [show factor c L γ T * dist u v = factor c (L * dist u v) γ T by unfold factor; ring]
    apply bound_integral h hT t _ _ (by positivity)
    intro r
    unfold integrand
    rw [← map_sub]
    apply ((R r).le_opNorm _).trans
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [← dist_eq_norm]
    exact (hL.dist_le_mul _ (mem u hu _) _ (mem v hv _)).trans
      (mul_le_mul_of_nonneg_left (ContinuousMap.dist_apply_le_dist _) L.2)

private theorem small_time (c B L γ : ℝ) (hγ : γ < 1) :
    ∃ T : ℝ≥0, 0 < T ∧ T ≤ 1 ∧ factor c B γ T < 1/2 ∧ factor c L γ T < 1/2 := by
  have hp := sub_pos.mpr hγ
  have small (b : ℝ) : ∀ᶠ t : ℝ in 𝓝[>] 0, c * b * t ^ (1 - γ) / (1 - γ) < 1/2 := by
    have hc : ContinuousAt (fun t : ℝ => c * b * t ^ (1 - γ) / (1 - γ)) 0 :=
      (continuousAt_const.mul (continuousAt_id.rpow_const (Or.inr hp.le))).div_const _
    exact (hc.continuousWithinAt (s := Ioi 0)).eventually (gt_mem_nhds
      (show c*b*(0:ℝ)^(1-γ)/(1-γ) < 1/2 by rw [Real.zero_rpow hp.ne']; norm_num))
  obtain ⟨t,ht,h1,hB,hL⟩ := (eventually_mem_nhdsWithin.and
    ((eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1))).and
      ((small B).and (small L)))).exists
  exact ⟨⟨t, (show 0 < t from ht).le⟩, ht, (show t < 1 from h1).le, hB,hL⟩

private theorem sup_bound (S : C0Semigroup 𝕜 X) (t : ℝ≥0) (ht : t ≤ 1) :
    ‖S.operators t‖ ≤ ⨆ r : Icc (0 : ℝ≥0) 1, ‖S.operators r‖ := by
  obtain ⟨C,_,hC⟩ := SemigroupFacts.bounded_on_interval S 1
  refine le_ciSup (f := fun r : Icc (0 : ℝ≥0) 1 => ‖S.operators r‖) ?_ ⟨t,bot_le,ht⟩
  exact ⟨C, forall_mem_range.mpr fun r => hC r r.property.2⟩

private theorem growth {a : ℝ} (ha : 0 ≤ a) {L : ℝ≥0}
    (hL : LipschitzOnWith L F (Metric.closedBall 0 a)) :
    ∀ z ∈ Metric.closedBall (0 : X) a, ‖F z‖ ≤ ‖F 0‖ + L * a := by
  intro z hz
  have hd := hL.dist_le_mul z hz 0 (Metric.mem_closedBall_self ha)
  rw [← dist_zero_right (F z), add_comm, ← dist_zero_right (F 0)]
  exact (dist_triangle _ (F 0) _).trans (add_le_add_left
    (hd.trans (mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp hz) L.2)) _)

theorem local_fixed_point (h : Data S R F c γ) (K : ℝ) (hK : 0 ≤ K) :
    ∃ (L : ℝ≥0) (T : ℝ≥0), 0 < T ∧ T ≤ 1 ∧
      LipschitzOnWith L F (Metric.closedBall 0 (radius S K)) ∧
      factor c (‖F 0‖ + L * radius S K) γ T < 1/2 ∧ factor c L γ T < 1/2 ∧
      ∀ x : X, ‖x‖ ≤ K → ∃! u : Path T X,
        (∀ t, dist (u t) (free S x T t) ≤ 1) ∧
        ∀ t, u t = free S x T t + term R F u t := by
  have ha : 0 ≤ radius S K := add_nonneg
    (mul_nonneg ((norm_nonneg _).trans (sup_bound S 1 le_rfl)) hK) zero_le_one
  obtain ⟨L,hL⟩ := h.lip _ ha
  let B := ‖F 0‖ + L * radius S K
  obtain ⟨T,hT0,hT,hb,hl⟩ := small_time c B L γ h.lt
  refine ⟨L,T,hT0,hT,hL,hb,hl,?_⟩
  intro x hx
  let p : Path T X := ⟨free S x T, free_cont S x T⟩
  let A := Metric.closedBall p 1
  have mem (u : Path T X) : u ∈ A ↔ ∀ t, dist (u t) (free S x T t) ≤ 1 :=
    ContinuousMap.dist_le zero_le_one
  have range_bound (u : A) (t : Time T) : ‖u.val t‖ ≤ radius S K := by
    have ht : t.val.toNNReal ≤ 1 := (Real.toNNReal_le_iff_le_coe.mpr t.property.2).trans hT
    rw [← dist_zero_right, radius, add_comm]
    apply (dist_triangle _ (free S x T t) _).trans
    rw [dist_zero_right]
    exact add_le_add ((mem _).mp u.property t)
      (((S.operators t.val.toNNReal).le_opNorm x).trans
        (mul_le_mul (sup_bound S _ ht) hx (norm_nonneg _)
          ((norm_nonneg _).trans (sup_bound S _ ht))))
  have est (u v : A) := estimates h T hT _ _ L (growth ha hL) hL
    u.val v.val (range_bound u) (range_bound v)
  let P : A → A := fun u =>
    ⟨⟨fun t => free S x T t + term R F u.val t, (finite_interval h T u.val x).2.2⟩, by
      apply (mem _).mpr
      intro t
      change dist (free S x T t + term R F u.val t) (free S x T t) ≤ 1
      rw [add_comm, dist_add_self_left]
      exact (est u u t).1.trans (hb.le.trans (by norm_num))⟩
  have hp : ContractingWith (1/2 : ℝ≥0) P := by
    refine ⟨by norm_num, lipschitzWith_iff_dist_le_mul.mpr ?_⟩
    intro u v
    change dist (P u).val (P v).val ≤ ((↑(1/2 : ℝ≥0) : ℝ) * dist u.val v.val)
    rw [ContinuousMap.dist_le (by positivity)]
    intro t
    change dist (free S x T t + term R F u.val t) (free S x T t + term R F v.val t) ≤ _
    rw [dist_add_left]
    exact (est u v t).2.trans (mul_le_mul_of_nonneg_right (by simpa using hl.le) dist_nonneg)
  let : CompleteSpace A := Metric.isClosed_closedBall.isComplete.completeSpace_coe
  let : Nonempty A := ⟨⟨p, Metric.mem_closedBall_self zero_le_one⟩⟩
  let u := hp.fixedPoint P
  have he : P u = u := hp.fixedPoint_isFixedPt
  refine ⟨u.val, ⟨(mem _).mp u.property, fun t => ?_⟩, ?_⟩
  · exact congrArg (fun w : A => w.val t) he.symm
  · rintro v ⟨hv,hv'⟩
    let w : A := ⟨v,(mem v).mpr hv⟩
    have hw : P w = w := Subtype.ext (ContinuousMap.ext fun t => (hv' t).symm)
    exact congrArg Subtype.val (hp.fixedPoint_unique' hw he)

end FourVolumes.EQ01.VolterraLocal
