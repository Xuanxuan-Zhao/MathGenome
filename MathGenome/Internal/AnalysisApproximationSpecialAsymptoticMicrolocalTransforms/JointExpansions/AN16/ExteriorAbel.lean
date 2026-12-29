import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.ExteriorAbel
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
open Set MeasureTheory Filter Topology
noncomputable section
namespace JointExpansions.AN16.ExteriorAbel

variable {h : ℝ → ℂ} {a b t u : ℝ}

theorem convergence {h : ℝ → ℂ} (hh : Profile h) {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    IntegrableOn (fun u => (u - t) ^ (a - 1) • h u) (Ioi t) := by
  obtain ⟨n, hn⟩ := exists_nat_gt a
  obtain ⟨C, hC⟩ := hh.2 (n + 2)
  obtain ⟨R, hR⟩ := eventually_atTop.1 (hC.and (eventually_ge_atTop (t + 1)))
  have htR : t < R := by linarith [(hR R le_rfl).2]
  rw [← Ioc_union_Ioi_eq_Ioi htR.le]
  apply IntegrableOn.union
  · have hi := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := R-t)
      (r := a-1) (by linarith)).comp_sub_right t
    rw [zero_add, sub_add_cancel] at hi
    exact (hi.smul_continuousOn (hh.1.mono (by
      rw [uIcc_of_le htR.le]
      exact fun x hx => ht.trans_le hx.1))).1
  apply ((integrableOn_Ioi_rpow_of_lt (a := (-2 : ℝ)) (by norm_num)
    (ht.trans htR)).mul_const C).mono'
  · apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
    exact (continuousOn_of_forall_continuousAt fun x hx =>
      ((continuousAt_id.sub continuousAt_const).rpow_const
        (Or.inl (sub_pos.mpr (htR.trans hx)).ne'))).smul
          (hh.1.mono (Ioi_subset_Ioi (ht.trans htR).le))
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  obtain ⟨hc, hx'⟩ := hR x (le_of_lt hx)
  have xp : 0 < x := by linarith
  have dx : 1 ≤ x - t := by linarith
  have k : (x-t) ^ (a-1) ≤ x ^ n := by
    refine (Real.rpow_le_rpow_of_exponent_le dx (show a-1 ≤ (n:ℝ) by linarith)).trans ?_
    rw [Real.rpow_natCast]
    exact pow_le_pow_left₀ (by linarith) (by linarith) _
  rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ x-t) _),
    Real.rpow_neg xp.le, Real.rpow_two, inv_mul_eq_div, le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right k (norm_nonneg _))
    (sq_nonneg x)).trans ?_
  rw [pow_add] at hc
  convert hc using 1
  ring

theorem beta_pos {b a : ℝ} (hb : 0 < b) (ha : 0 < a) :
    IntegrableOn (fun v : ℝ => v ^ (b - 1) * (1 - v) ^ (a - 1)) (Ioo 0 1) ∧
    0 < beta b a := by
  have hi := (Complex.betaIntegral_convergent (u := b) (v := a) (by simpa) (by simpa)).norm.1
  have hi' : IntegrableOn (fun v : ℝ => v ^ (b - 1) * (1 - v) ^ (a - 1)) (Ioo 0 1) := by
    apply (hi.mono_set Ioo_subset_Ioc_self).congr_fun _ measurableSet_Ioo
    intro x hx
    dsimp
    rw [norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub (1 : ℝ) x,
      Complex.norm_cpow_eq_rpow_re_of_pos hx.1,
      Complex.norm_cpow_eq_rpow_re_of_pos (sub_pos.mpr hx.2)]
    simp
  have hp (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) : 0 < x ^ (b-1) * (1-x) ^ (a-1) :=
    mul_pos (Real.rpow_pos_of_pos hx.1 _) (Real.rpow_pos_of_pos (sub_pos.mpr hx.2) _)
  refine ⟨hi', (setIntegral_pos_iff_support_of_nonneg_ae ?_ hi').2 ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx using (hp x hx).le
  · exact lt_of_lt_of_le (show 0 < volume (Ioo (0:ℝ) 1) by simp)
      (measure_mono fun x hx => ⟨(hp x hx).ne', hx⟩)

private def weight (a b t u w : ℝ) := (w-t) ^ (b-1) * (u-w) ^ (a-1)

private theorem scaled (htu : t < u) :
    ∫ w in Ioo t u, weight a b t u w = beta b a * (u-t) ^ (a+b-1) := by
  have d := sub_pos.mpr htu
  have e := intervalIntegral.integral_comp_mul_add (a := 0) (b := 1)
    (weight a b t u) d.ne' t
  rw [mul_zero, zero_add, mul_one, sub_add_cancel, intervalIntegral.integral_of_le htu.le,
    integral_Ioc_eq_integral_Ioo, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, smul_eq_mul] at e
  rw [← mul_inv_cancel_left₀ d.ne' (∫ w in Ioo t u, weight a b t u w), ← e]
  have p : (u-t) ^ (a+b-1) = (u-t) * ((u-t) ^ (b-1) * (u-t) ^ (a-1)) := by
    rw [← Real.rpow_add d, show a+b-1 = 1 + ((b-1)+(a-1)) by ring,
      Real.rpow_add d, Real.rpow_one]
  rw [p, mul_comm (beta b a), mul_assoc, beta]
  congr 1
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro x hx
  dsimp only [weight]
  rw [add_sub_cancel_right, show u - ((u-t)*x+t) = (u-t)*(1-x) by ring,
    Real.mul_rpow d.le (le_of_lt hx.1), Real.mul_rpow d.le (sub_nonneg.mpr hx.2.le)]
  ring

private theorem weight_int (ha : 0 < a) (hb : 0 < b) (htu : t < u) :
    IntegrableOn (weight a b t u) (Ioo t u) := by
  by_contra hn
  exact (mul_pos (beta_pos hb ha).2 (Real.rpow_pos_of_pos (sub_pos.mpr htu) (a+b-1))).ne'
    ((scaled htu).symm.trans (integral_undef hn))

private theorem compose_aux (hh : Profile h) (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    IntegrableOn (fun w => (w-t) ^ (b-1) • abel a h w) (Ioi t) ∧
    abel b (abel a h) t = beta b a • abel (a+b) h t := by
  let F := fun w u : ℝ => (if w < u then weight a b t u w else 0) • h u
  let μ := volume.restrict (Ioi t)
  have hm : AEStronglyMeasurable (Function.uncurry F) (μ.prod μ) := by
    have hm' : Measurable (fun z : ℝ × ℝ =>
        if z.1 < z.2 then weight a b t z.2 z.1 else 0) := by
      apply Measurable.ite (measurableSet_lt measurable_fst measurable_snd) _ measurable_const
      unfold weight
      fun_prop
    exact hm'.aestronglyMeasurable.smul
      ((hh.1.mono (Ioi_subset_Ioi ht.le)).aestronglyMeasurable measurableSet_Ioi).comp_snd
  have col (u : ℝ) : (fun w => F w u) =
      (Iio u).indicator (fun w => weight a b t u w • h u) := by
    ext w
    by_cases hw : w < u <;> simp [F, indicator, hw]
  have hi : Integrable (Function.uncurry F) (μ.prod μ) := by
    apply (integrable_prod_iff' hm).2
    simp only [Function.uncurry, μ]
    constructor
    · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := t))] with u hu
      rw [col, integrable_indicator_iff measurableSet_Iio, IntegrableOn,
        Measure.restrict_restrict measurableSet_Iio, Iio_inter_Ioi]
      exact (weight_int ha hb hu).smul_const _
    · apply ((convergence hh (add_pos ha hb) ht).norm.const_mul (beta b a)).congr
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      change _ = ∫ w in Ioi t, ‖F w u‖
      have ec (w : ℝ) : ‖F w u‖ = (Iio u).indicator (fun w => ‖weight a b t u w • h u‖) w := by
        by_cases hw : w < u <;> simp [F, indicator, hw]
      simp_rw [ec]
      rw [setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio]
      have he : ∫ w in Ioo t u, ‖weight a b t u w • h u‖ =
          ∫ w in Ioo t u, weight a b t u w * ‖h u‖ := by
        apply setIntegral_congr_fun measurableSet_Ioo
        intro w hw
        dsimp only [weight]
        rw [norm_smul, Real.norm_of_nonneg (mul_nonneg
          (Real.rpow_nonneg (sub_nonneg.mpr hw.1.le) _) (Real.rpow_nonneg (sub_nonneg.mpr hw.2.le) _))]
      rw [he, integral_mul_const, scaled hu, norm_smul,
        Real.norm_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr (le_of_lt hu)) _), mul_assoc]
  have row (w : ℝ) (hw : t < w) :
      ∫ u in Ioi t, F w u = (w-t) ^ (b-1) • abel a h w := by
    have e : F w = (Ioi w).indicator (fun u => weight a b t u w • h u) := by
      ext u
      by_cases hu : w < u <;> simp [F, indicator, hu]
    rw [e, setIntegral_indicator measurableSet_Ioi, inter_eq_right.mpr (Ioi_subset_Ioi hw.le)]
    simp only [weight, mul_smul, integral_smul, abel]
  constructor
  · exact hi.integral_prod_left.congr (ae_restrict_of_forall_mem measurableSet_Ioi row)
  · unfold abel
    refine (setIntegral_congr_fun measurableSet_Ioi (fun w hw => (row w hw).symm)).trans ?_
    rw [integral_integral_swap hi, ← integral_smul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    dsimp only [μ]
    rw [col, setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio, integral_smul_const,
      scaled hu, mul_smul]

theorem composition {h : ℝ → ℂ} (hh : Profile h) {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    abel b (abel a h) t = beta b a • abel (a+b) h t :=
  (compose_aux hh ha hb ht).2

private theorem tail_deriv (hc : ContinuousOn h (Ioi 0))
    (hi : ∀ x : ℝ, 0 < x → IntegrableOn h (Ioi x)) (ht : 0 < t) :
    HasDerivAt (abel 1 h) (-h t) t := by
  have hlt : t < t+1 := by linarith
  have hI := (intervalIntegrable_iff_integrableOn_Ioc_of_le hlt.le).2
    ((hi t ht).mono_set Ioc_subset_Ioi_self)
  have hd := intervalIntegral.integral_hasDerivAt_left hI
    (hc.stronglyMeasurableAtFilter isOpen_Ioi t ht) (hc.continuousAt (Ioi_mem_nhds ht))
  apply (hd.add_const (∫ u in Ioi (t+1), h u)).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht hlt] with x hx
  simp only [abel, sub_self, Real.rpow_zero, one_smul, intervalIntegral.integral_of_le hx.2.le]
  rw [← setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    ((hi x hx.1).mono_set Ioc_subset_Ioi_self) (hi _ (ht.trans hlt)),
    Ioc_union_Ioi_eq_Ioi hx.2.le]

private theorem beta_one (ha : 0 < a) : beta 1 a = a⁻¹ := by
  simp only [beta, sub_self, Real.rpow_zero, one_mul]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ (a-1)) 1,
    sub_self, sub_zero, integral_rpow (Or.inl (by linarith)), sub_add_cancel,
    Real.one_rpow, Real.zero_rpow ha.ne', sub_zero, one_div]

private theorem next_deriv (hh : Profile h) (ha : 0 < a)
    (hc : ContinuousOn (abel a h) (Ioi 0)) (ht : 0 < t) :
    HasDerivAt (abel (a+1) h) ((-a) • abel a h t) t := by
  have hi (x : ℝ) (hx : 0 < x) : IntegrableOn (abel a h) (Ioi x) := by
    simpa using (compose_aux hh ha zero_lt_one hx).1
  rw [neg_smul, ← smul_neg]
  apply ((tail_deriv hc hi ht).const_smul a).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ht] with x hx
  rw [Pi.smul_apply, composition hh ha zero_lt_one hx, beta_one ha,
    smul_inv_smul₀ ha.ne']

private theorem integer_orders (hh : Profile h) {M : ℕ} (hM : 0 < M) :
    ContinuousOn (abel M h) (Ioi 0) ∧ ∀ t : ℝ, 0 < t →
    iteratedDeriv M (abel M h) t = ((-1 : ℝ) ^ M * (M - 1).factorial) • h t := by
  induction M, hM using Nat.le_induction with
  | base =>
    have hi (x : ℝ) (hx : 0 < x) : IntegrableOn h (Ioi x) := by
      simpa using convergence hh zero_lt_one hx
    rw [Nat.cast_one]
    refine ⟨fun x hx => (tail_deriv hh.1 hi hx).continuousAt.continuousWithinAt, ?_⟩
    intro t ht
    simpa using (tail_deriv hh.1 hi ht).deriv
  | succ n hn ih =>
    have hp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n from hn)
    rw [Nat.cast_succ]
    refine ⟨fun x hx => (next_deriv hh hp ih.1 hx).continuousAt.continuousWithinAt, ?_⟩
    intro t ht
    have he : deriv (abel ((n:ℝ)+1) h) =ᶠ[𝓝 t] (-(n:ℝ)) • abel n h := by
      filter_upwards [Ioi_mem_nhds ht] with x hx using (next_deriv hh hp ih.1 hx).deriv
    rw [iteratedDeriv_succ', (he.iteratedDeriv n).eq_of_nhds, iteratedDeriv_const_smul_field,
      ih.2 t ht, smul_smul, Nat.add_sub_cancel, pow_succ]
    congr 1
    have ef : n.factorial = n * (n-1).factorial := by
      cases n with
      | zero => omega
      | succ k => exact Nat.factorial_succ k
    rw [ef, Nat.cast_mul]
    ring

theorem differentiation {h : ℝ → ℂ} (hh : Profile h) {M : ℕ} (hM : 0 < M) {t : ℝ} (ht : 0 < t) :
    iteratedDeriv M (abel M h) t = ((-1 : ℝ) ^ M * (M - 1).factorial) • h t :=
  (integer_orders hh hM).2 t ht

end JointExpansions.AN16.ExteriorAbel
