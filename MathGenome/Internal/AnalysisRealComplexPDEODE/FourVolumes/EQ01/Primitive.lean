import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Primitive
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.TimeDerivative
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory Set Function Filter intervalIntegral
open scoped Topology ContDiff
noncomputable section
namespace FourVolumes.EQ01
variable {X Y Z : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
  {s t : ℝ} {u g : ℝ → X} {v h : ℝ → Y}

open AbsolutelyContinuousOnInterval in
omit [CompleteSpace X] in
private theorem ac_of_increments (hst : s ≤ t) (hg : IntervalIntegrable g volume s t)
    (hu : ∀ x ∈ Icc s t, u x - u s = ∫ r in s..x, g r) :
    AbsolutelyContinuousOnInterval u s t := by
  have hs : s ∈ uIcc s t := left_mem_uIcc
  have H := hg.norm.absolutelyContinuousOnInterval_intervalIntegral hs
  unfold AbsolutelyContinuousOnInterval at H ⊢
  refine squeeze_zero' (Eventually.of_forall fun E => Finset.sum_nonneg fun _ _ => dist_nonneg)
    ?_ H
  apply eventually_inf_principal.mpr
  filter_upwards with E hE
  refine Finset.sum_le_sum fun i hi => ?_
  obtain ⟨hx, hy⟩ := hE.1 i hi
  have hi' : ∀ x ∈ uIcc s t, IntervalIntegrable g volume s x :=
    fun _ hx => hg.mono_set (uIcc_subset_uIcc hs hx)
  have ax := hi' _ hx
  have ay := hi' _ hy
  rw [uIcc_of_le hst] at hx hy
  rw [dist_eq_norm, Real.dist_eq, ← sub_sub_sub_cancel_right _ _ (u s),
    hu _ hx, hu _ hy, integral_interval_sub_left ax ay,
    integral_interval_sub_left ax.norm ay.norm]
  exact norm_integral_le_abs_integral_norm

/-- Integrate over the triangle s < y < x ≤ t in both orders. -/
private theorem pair_increments (B : X →L[ℝ] Y →L[ℝ] Z)
    (hst : s ≤ t) (hg : IntegrableOn g (Ioc s t)) (hh : IntegrableOn h (Ioc s t))
    (hu : ∀ x ∈ Icc s t, ∀ y ∈ Icc s t, x ≤ y → u y - u x = ∫ r in Ioc x y, g r)
    (hv : ∀ x ∈ Icc s t, ∀ y ∈ Icc s t, x ≤ y → v y - v x = ∫ r in Ioc x y, h r) :
    IntegrableOn (fun r => B (g r) (v r)) (Ioc s t) ∧
    IntegrableOn (fun r => B (u r) (h r)) (Ioc s t) ∧
    B (u t) (v t) - B (u s) (v s) =
      (∫ r in Ioc s t, B (g r) (v r)) + ∫ r in Ioc s t, B (u r) (h r) := by
  let μ := volume.restrict (Ioc s t)
  let F := fun x y : ℝ => if y < x then B (g x) (h y) else 0
  have hF : Integrable (uncurry F) (μ.prod μ) :=
    (Integrable.op_fst_snd B.continuous₂ ⟨‖B‖, B.le_opNorm₂⟩ hg hh).indicator
      (measurableSet_lt measurable_snd measurable_fst)
  have L : (fun x => ∫ y, F x y ∂μ) =ᵐ[μ]
      (fun x => B (g x) (v x) - B (g x) (v s)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    change (∫ y, (Iio x).indicator (fun y => B (g x) (h y)) y ∂μ) = _
    have e : Iio x ∩ Ioc s t = Ioo s x := by ext; simp; grind
    unfold μ
    rw [MeasureTheory.integral_indicator measurableSet_Iio,
      Measure.restrict_restrict measurableSet_Iio, e, ← integral_Ioc_eq_integral_Ioo,
      ← map_sub, hv s (left_mem_Icc.mpr hst) x (Ioc_subset_Icc_self hx) hx.1.le]
    exact (B (g x)).integral_comp_comm (hh.mono_set (Ioc_subset_Ioc le_rfl hx.2))
  have R : (fun y => ∫ x, F x y ∂μ) =ᵐ[μ]
      (fun y => B (u t) (h y) - B (u y) (h y)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    change (∫ x, (Ioi y).indicator (fun x => B.flip (h y) (g x)) x ∂μ) =
      B.flip (h y) (u t) - B.flip (h y) (u y)
    have e : Ioi y ∩ Ioc s t = Ioc y t := by ext; simp; grind
    unfold μ
    rw [MeasureTheory.integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
      e, ← map_sub, hu y (Ioc_subset_Icc_self hy) t (right_mem_Icc.mpr hst) hy.2]
    exact (B.flip (h y)).integral_comp_comm (hg.mono_set (Ioc_subset_Ioc hy.1.le le_rfl))
  have a : Integrable (fun x => B (g x) (v s)) μ := (B.flip (v s)).integrable_comp hg
  have b : Integrable (fun y => B (u t) (h y)) μ := (B (u t)).integrable_comp hh
  have c : Integrable (fun x => B (g x) (v x)) μ := by
    exact ((hF.integral_prod_left.congr L).add a).congr (Eventually.of_forall fun x => sub_add_cancel _ _)
  have d : Integrable (fun y => B (u y) (h y)) μ := by
    exact (b.sub (hF.integral_prod_right.congr R)).congr (Eventually.of_forall fun y => sub_sub_cancel _ _)
  refine ⟨c, d, ?_⟩
  have E := (integral_congr_ae L).symm.trans
    ((integral_integral_swap (f := F) hF).trans (integral_congr_ae R))
  have A : (∫ x, B (g x) (v s) ∂μ) = B (u t) (v s) - B (u s) (v s) := by
    change _ = B.flip (v s) (u t) - B.flip (v s) (u s)
    rw [← map_sub, hu _ (left_mem_Icc.mpr hst) _ (right_mem_Icc.mpr hst) hst]
    exact (B.flip (v s)).integral_comp_comm hg
  rw [MeasureTheory.integral_sub c a, MeasureTheory.integral_sub b d, A,
    (B (u t)).integral_comp_comm hh, ← hv _ (left_mem_Icc.mpr hst) _ (right_mem_Icc.mpr hst) hst,
    map_sub] at E
  unfold μ at E
  linear_combination (norm := abel) - E


variable {T : {t : ℝ // 0 < t}}

private theorem test_primitive {f : ℝ → ℝ} (hf : Time.IsTimeTest T f)
    (hz : ∫ x, f x = 0) : ∃ p, Time.IsTimeTest T p ∧ deriv p = f := by
  let p := fun t => ∫ x in (0 : ℝ)..t, f x
  have hd : ∀ t, HasDerivAt p (f t) t := fun t =>
    integral_hasDerivAt_right (hf.1.continuous.intervalIntegrable _ _)
      hf.1.continuous.stronglyMeasurable.stronglyMeasurableAtFilter hf.1.continuous.continuousAt
  have he : deriv p = f := funext fun t => (hd t).deriv
  have ht := T.property
  let K := insert (T.val / 2) (tsupport f)
  have hk : IsCompact K := (show IsCompact (tsupport f) from hf.2.1).insert _
  have hn : K.Nonempty := ⟨_, mem_insert _ _⟩
  have hs : K ⊆ Ioo 0 T.val := insert_subset (by constructor <;> linarith) hf.2.2
  obtain ⟨a, ha, hmin⟩ := hk.exists_isLeast hn
  obtain ⟨b, hb, hmax⟩ := hk.exists_isGreatest hn
  have hsub : support f ⊆ K := (subset_tsupport f).trans (subset_insert _ _)
  have ha0 := (hs ha).1
  have hbt := (hs hb).2
  have hp : tsupport p ⊆ Icc a b := by
    apply closure_minimal _ isClosed_Icc
    intro x hx
    change p x ≠ 0 at hx
    constructor
    · by_contra! h
      apply hx
      refine (intervalIntegral.integral_congr (g := fun _ => 0) ?_).trans
        intervalIntegral.integral_zero
      intro y hy
      by_contra hne
      exact (not_lt_of_ge (hmin (hsub hne))) (lt_of_le_of_lt hy.2 (max_lt ha0 h))
    · by_contra! h
      apply hx
      exact (integral_eq_integral_of_support_subset (fun y hy =>
        ⟨(hs (hsub hy)).1, (hmax (hsub hy)).trans h.le⟩)).trans hz
  refine ⟨p, ⟨contDiff_infty_iff_deriv.mpr ⟨fun x => (hd x).differentiableAt, he.symm ▸ ?_⟩,
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hp,
    hp.trans (Icc_subset_Ioo ha0 hbt)⟩, he⟩
  exact hf.1

private theorem unit_test (T : {t : ℝ // 0 < t}) :
    ∃ f, Time.IsTimeTest T f ∧ ∫ x, f x = 1 := by
  have ht := T.property
  let b : ContDiffBump (T.val / 2) := ⟨T.val / 8, T.val / 4, by linarith, by linarith⟩
  refine ⟨b.normed volume, ⟨b.contDiff_normed, b.hasCompactSupport_normed, ?_⟩,
    b.integral_normed⟩
  rw [b.tsupport_normed_eq, Real.closedBall_eq_Icc]
  change Icc (T.val / 2 - T.val / 4) (T.val / 2 + T.val / 4) ⊆ Ioo 0 T.val
  apply Icc_subset_Ioo <;> linarith

omit [CompleteSpace X] in
private theorem smul_int (hu : Integrable u (Time.timeMeasure T)) {f : ℝ → ℝ}
    (hf : Continuous f) : Integrable (fun x => f x • u x) (Time.timeMeasure T) := by
  have h := (intervalIntegrable_iff_integrableOn_Ioo_of_le T.property.le
    (f := u) (μ := volume)).mpr hu
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le T.property.le).mp
    (h.continuousOn_smul hf.continuousOn)


/-- A unit-integral bump reduces every test to the derivative of a test. -/
private theorem constant_of_tests (hu : Integrable u (Time.timeMeasure T))
    (h : ∀ p, Time.IsTimeTest T p → (∫ x, deriv p x • u x ∂Time.timeMeasure T) = 0) :
    ∃ c, u =ᵐ[Time.timeMeasure T] fun _ => c := by
  obtain ⟨b, hb, hb1⟩ := unit_test T
  let c := ∫ x, b x • u x ∂Time.timeMeasure T
  have hc : Integrable (fun _ => c) (Time.timeMeasure T) := by
    unfold Time.timeMeasure Time.timeInterval
    exact integrable_const _
  refine ⟨c, ?_⟩
  have z : ∀ᵐ x ∂volume, x ∈ Ioo 0 T.val → (u x - c) = 0 := by
    apply isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (f := fun x => u x - c)
    · exact (show IntegrableOn (fun x => u x - c) (Ioo 0 T.val) volume from
        hu.sub hc).locallyIntegrableOn
    intro f hf hk hs
    let a := ∫ x, f x
    have ha : Time.IsTimeTest T (fun x => f x - a • b x) := by
      refine ⟨hf.sub ((contDiff_const (c := a)).smul hb.1), hk.sub (hb.2.1.smul_left
        (f := fun _ => a)), (tsupport_sub _ _).trans (union_subset hs ?_)⟩
      exact (tsupport_smul_subset_right (fun _ => a) b).trans hb.2.2
    have hi : ∫ x, f x - a • b x = 0 := by
      rw [MeasureTheory.integral_sub (g := fun x => a • b x) (hf.continuous.integrable_of_hasCompactSupport hk)
        ((hb.1.continuous.integrable_of_hasCompactSupport hb.2.1).smul a),
        MeasureTheory.integral_smul, hb1, smul_eq_mul, mul_one]
      exact sub_self _
    obtain ⟨p, hp, he⟩ := test_primitive ha hi
    have H := h p hp
    rw [he] at H
    simp only [sub_smul, smul_assoc] at H
    rw [MeasureTheory.integral_sub (g := fun x => a • b x • u x) (smul_int hu hf.continuous)
      ((smul_int hu hb.1.continuous).smul a), MeasureTheory.integral_smul] at H
    have hf0 : ∀ x, x ∉ Ioo 0 T.val → f x = 0 :=
      fun x hx => by_contra fun hn => hx (hs (subset_tsupport f hn))
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo 0 T.val)
      (fun x hx => by rw [hf0 x hx, zero_smul])]
    simp only [smul_sub]
    rw [MeasureTheory.integral_sub (μ := volume.restrict (Ioo 0 T.val)) (smul_int hu hf.continuous) (smul_int hc hf.continuous),
      _root_.integral_smul_const, setIntegral_eq_integral_of_forall_compl_eq_zero hf0]
    exact H
  exact (ae_restrict_iff' measurableSet_Ioo).mpr (z.mono fun x hx hxt => sub_eq_zero.mp (hx hxt))

omit [NormedSpace ℝ X] [CompleteSpace X] in
private theorem int_time (hg : Integrable g (Time.timeMeasure T)) :
    IntervalIntegrable g volume 0 T.val :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le T.property.le).mpr hg

omit [CompleteSpace X] in
private theorem primitive_inc (hg : IntervalIntegrable g volume 0 T.val)
    (x : ℝ) (hx : x ∈ Icc 0 T.val) (y : ℝ) (hy : y ∈ Icc 0 T.val) (hxy : x ≤ y) :
    (∫ r in (0 : ℝ)..y, g r) - (∫ r in (0 : ℝ)..x, g r) = ∫ r in Ioc x y, g r := by
  rw [← uIcc_of_le T.property.le] at hx hy
  rw [integral_interval_sub_left (hg.mono_set (uIcc_subset_uIcc left_mem_uIcc hy))
    (hg.mono_set (uIcc_subset_uIcc left_mem_uIcc hx)), integral_of_le hxy]


omit [NormedSpace ℝ X] [CompleteSpace X] in
private theorem time_int_of_cont (hu : ContinuousOn u (Icc 0 T.val)) :
    Integrable u (Time.timeMeasure T) :=
  (hu.integrableOn_Icc (μ := volume)).mono_set Ioo_subset_Icc_self

private theorem primitive_weak (hg : IntervalIntegrable g volume 0 T.val)
    (p : ℝ → ℝ) (hp : Time.IsTimeTest T p) :
    -(∫ x, deriv p x • (∫ r in (0 : ℝ)..x, g r) ∂Time.timeMeasure T) =
      ∫ x, p x • g x ∂Time.timeMeasure T := by
  have hd := (contDiff_infty_iff_deriv.mp hp.1).2.continuous
  have hp' : ∀ x ∈ Icc 0 T.val, ∀ y ∈ Icc 0 T.val, x ≤ y →
      p y - p x = ∫ r in Ioc x y, deriv p r := by
    intro x _ y _ hxy
    rw [← integral_of_le hxy, integral_deriv_eq_sub
      (fun z _ => hp.1.differentiable (by simp) z) (hd.intervalIntegrable _ _)]
  have E := (pair_increments (ContinuousLinearMap.lsmul ℝ ℝ (E := X))
    T.property.le (hd.intervalIntegrable 0 T.val).1 hg.1 hp'
    (u := p) (v := fun x => ∫ r in (0 : ℝ)..x, g r) (primitive_inc hg)).2.2
  have h0 : p 0 = 0 := by
    by_contra h
    exact lt_irrefl _ (hp.2.2 (subset_tsupport p h)).1
  have ht : p T.val = 0 := by
    by_contra h
    exact lt_irrefl _ (hp.2.2 (subset_tsupport p h)).2
  simp only [ContinuousLinearMap.lsmul_apply, h0, ht, zero_smul, sub_zero] at E
  unfold Time.timeMeasure Time.timeInterval
  rw [restrict_Ioo_eq_restrict_Ioc]
  exact neg_eq_of_add_eq_zero_right E.symm

theorem primitiveRepresentative : Time.primitiveRepresentative := by
  intro T X _ _ _ u g hu hg hd
  let P := fun t => ∫ r in (0 : ℝ)..t, g r
  have hi := int_time hg
  have hac : AbsolutelyContinuousOnInterval P 0 T.val := by
    apply ac_of_increments T.property.le hi
    intro x _
    simp [P]
  have hpc := hac.continuousOn
  rw [uIcc_of_le T.property.le] at hpc
  have hpi := time_int_of_cont hpc
  obtain ⟨c, hc⟩ := constant_of_tests (T := T) (u := fun x => u x - P x)
    (hu.sub hpi) (by
      intro p hp
      have h := (contDiff_infty_iff_deriv.mp hp.1).2.continuous
      simp only [smul_sub]
      rw [MeasureTheory.integral_sub (smul_int hu h) (smul_int hpi h), sub_eq_zero]
      exact neg_injective ((hd.2.2 p hp).trans (primitive_weak hi p hp).symm))
  have he : u =ᵐ[Time.timeMeasure T] fun x => c + P x :=
    hc.mono fun x hx => sub_eq_iff_eq_add.mp hx
  have hcont : ContinuousOn (fun x => c + P x) (Icc 0 T.val) :=
    continuousOn_const.add hpc
  refine ⟨c, he, ?_, hcont, ?_⟩
  · apply ac_of_increments T.property.le hi
    intro x _
    simp
  · intro V hV hv
    apply Measure.eqOn_Icc_of_ae_eq volume T.property.ne _ hV hcont
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact hv.symm.trans he


private theorem continuous_inc (hu : ContinuousOn u (Icc 0 T.val))
    (hg : Integrable g (Time.timeMeasure T)) (hd : Time.HasTimeDeriv T u g)
    (x : ℝ) (hx : x ∈ Icc 0 T.val) (y : ℝ) (hy : y ∈ Icc 0 T.val) (hxy : x ≤ y) :
    u y - u x = ∫ r in Ioc x y, g r := by
  obtain ⟨c, _, _, _, h⟩ := primitiveRepresentative T u g (time_int_of_cont hu) hg hd
  have e := h u hu (EventuallyEq.refl _ _)
  rw [e hx, e hy, add_sub_add_left_eq_sub]
  exact primitive_inc (int_time hg) x hx y hy hxy

theorem integratedProductRule : Time.integratedProductRule := by
  intro T X Y Z _ _ _ _ _ _ _ _ _ B u g v h hu hg hd hv hh he
  have H : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T.val →
      IntervalIntegrable (fun r => B (g r) (v r) + B (u r) (h r)) volume s t ∧
      B (u t) (v t) - B (u s) (v s) =
        ∫ r in s..t, B (g r) (v r) + B (u r) (h r) := by
    intro s t hs hst ht
    have sub := Icc_subset_Icc hs ht
    have sub' := Ioc_subset_Ioc hs ht
    obtain ⟨a, b, e⟩ := pair_increments B hst ((int_time hg).1.mono_set sub')
      ((int_time hh).1.mono_set sub')
      (u := u) (v := v)
      (fun x hx y hy => continuous_inc hu hg hd x (sub hx) y (sub hy))
      (fun x hx y hy => continuous_inc hv hh he x (sub hx) y (sub hy))
    refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mpr (a.add b), ?_⟩
    rw [integral_of_le hst, MeasureTheory.integral_add a b, e]
  exact ⟨ac_of_increments T.property.le (H 0 T.val le_rfl T.property.le le_rfl).1
    (fun x hx => (H 0 x le_rfl hx.1 hx.2).2), fun s t hs hst ht => (H s t hs hst ht).2⟩

end FourVolumes.EQ01
