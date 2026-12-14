import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZPeriodic
import Mathlib.Analysis.MellinTransform
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.NumberTheory.LSeries.SumCoeff

open Asymptotics Complex Filter Finset MeasureTheory Set
open scoped Asymptotics BigOperators Topology

namespace LocalUniformity.ZPeriodic

noncomputable section

private theorem sum_initialSegment (a : ℕ → ℂ) (n : ℕ) :
    (∑ j ∈ initialSegment n, a j) = ∑ j ∈ range n, a (j + 1) := by
  unfold initialSegment
  refine sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_Icc] at hj
    exact mem_range.mpr (by omega)
  · intro j hj k hk heq
    simp only [Finset.mem_Icc] at hj hk
    omega
  · intro j hj
    have hj' := mem_range.mp hj
    exact ⟨j + 1, Finset.mem_Icc.mpr (by omega), by omega⟩
  · intro j hj
    have hj' := (Finset.mem_Icc.mp hj).1
    rw [Nat.sub_add_cancel hj']

private theorem bound_of_periodic {f : ℕ → ℂ} {q : ℕ}
    (hq : 0 < q) (hf : Function.Periodic f q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖f n‖ ≤ C := by
  refine ⟨∑ j ∈ range q, ‖f j‖, sum_nonneg (fun _ _ => norm_nonneg _), fun n => ?_⟩
  rw [← hf.map_mod_nat n]
  exact single_le_sum (fun j _ => norm_nonneg (f j)) (mem_range.mpr (Nat.mod_lt _ hq))

theorem boundedRemainder : Spec.boundedRemainder := by
  intro a q hq ha
  let D (n : ℕ) : ℂ := (∑ j ∈ initialSegment n, a j) - periodMean a q * (n : ℂ)
  have hmean : periodMean a q * (q : ℂ) = ∑ j ∈ initialSegment q, a j :=
    div_mul_cancel₀ _ (by exact_mod_cast hq.ne')
  have hD : Function.Periodic D q := by
    intro n
    dsimp [D]
    have hadd : (∑ j ∈ initialSegment (n + q), a j) =
        (∑ j ∈ initialSegment q, a j) + (∑ j ∈ initialSegment n, a j) := by
      simp only [sum_initialSegment]
      rw [Nat.add_comm n q, sum_range_add]
      congr 1
      exact sum_congr rfl fun j _ => by
        rw [show q + j + 1 = j + 1 + q by omega, ha (j + 1) (Nat.succ_pos j)]
    rw [hadd, Nat.cast_add, mul_add, hmean]
    ring
  obtain ⟨C, hC, hbound⟩ := bound_of_periodic hq hD
  refine ⟨C + ‖periodMean a q‖, add_nonneg hC (norm_nonneg _), fun u hu => ?_⟩
  have hf : ‖((⌊u⌋₊ : ℝ) - u : ℝ)‖ ≤ 1 := by
    have hlo := Nat.floor_le (show 0 ≤ u by linarith)
    have hhi := Nat.lt_floor_add_one u
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have heq : remainder a q u =
      D ⌊u⌋₊ + periodMean a q * (((⌊u⌋₊ : ℝ) - u : ℝ) : ℂ) := by
    simp only [remainder, partialSum, D, ofReal_sub, ofReal_natCast]
    ring
  rw [heq]
  refine (norm_add_le _ _).trans (add_le_add (hbound _) ?_)
  rw [norm_mul, norm_real]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hf (norm_nonneg (periodMean a q))

private theorem measurable_remainder (a : ℕ → ℂ) (q : ℕ) : Measurable (remainder a q) := by
  unfold remainder partialSum
  have hm : Measurable (fun n : ℕ => ∑ j ∈ initialSegment n, a j) := Measurable.of_discrete
  exact (hm.comp Nat.measurable_floor).sub
    (measurable_const.mul Complex.continuous_ofReal.measurable)

theorem normalConvergence : Spec.normalConvergence := by
  intro a q hq ha δ hδ
  obtain ⟨C, hC, hbound⟩ := boundedRemainder a q hq ha
  have hg : IntegrableOn (fun u : ℝ => C * u ^ (-δ - 1)) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : -δ - 1 < -1) zero_lt_one).const_mul C
  refine ⟨_, hg, fun s hs => ?_⟩
  have hle (u : ℝ) (hu : 1 < u) : ‖kernel a q s u‖ ≤ C * u ^ (-δ - 1) := by
    rw [kernel, norm_mul, norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans hu)]
    refine mul_le_mul (hbound u hu.le) (Real.rpow_le_rpow_of_exponent_le hu.le ?_)
      (Real.rpow_nonneg (by linarith) _) hC
    simp only [neg_re, add_re, one_re]
    linarith
  have hpow : ContinuousOn (fun u : ℝ => (u : ℂ) ^ (-(s + 1))) (Ioi 1) := by
    intro u hu
    exact (continuousAt_ofReal_cpow_const _ _ (.inr (ne_of_gt (zero_lt_one.trans hu)))).continuousWithinAt
  refine ⟨hg.mono' ((measurable_remainder a q).aestronglyMeasurable.mul
    (hpow.aestronglyMeasurable measurableSet_Ioi)) ?_, hle⟩
  exact (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ hle)

theorem holomorphicIntegral : Spec.holomorphicIntegral := by
  intro a q hq ha s hs
  obtain ⟨C, hC, hbound⟩ := boundedRemainder a q hq ha
  let f : ℝ → ℂ := (Ioi (1 : ℝ)).indicator (remainder a q)
  have hf : Measurable f := (measurable_remainder a q).indicator measurableSet_Ioi
  have hf_bound (u : ℝ) : ‖f u‖ ≤ C := by
    by_cases hu : 1 < u
    · rw [show f u = remainder a q u from indicator_of_mem hu _]
      exact hbound u hu.le
    · rw [show f u = 0 from indicator_of_notMem hu _]
      simpa using hC
  have hloc : LocallyIntegrableOn f (Ioi 0) :=
    (locallyIntegrableOn_const C).mono hf.aestronglyMeasurable
      (ae_of_all _ fun u => by simpa [abs_of_nonneg hC] using hf_bound u)
  have htop : f =O[atTop] (fun u : ℝ => u ^ (-(0 : ℝ))) :=
    IsBigO.of_bound C (Eventually.of_forall fun u => by simpa using hf_bound u)
  have hbot : f =O[𝓝[>] (0 : ℝ)] (fun u : ℝ => u ^ (-(-s.re - 1))) := by
    apply IsBigO.of_bound 0
    have he : ∀ᶠ u : ℝ in 𝓝[>] 0, u < 1 :=
      nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)
    filter_upwards [he] with u hu
    rw [show f u = 0 from indicator_of_notMem (not_lt.mpr hu.le) _]
    simp
  have hdiff : DifferentiableAt ℂ (mellin f) (-s) :=
    mellin_differentiableAt_of_isBigO_rpow hloc htop (by simpa using hs) hbot (by simp)
  have heq : integralRemainder a q = fun w => mellin f (-w) := by
    funext w
    unfold mellin integralRemainder kernel
    have hind (u : ℝ) :
        (u : ℂ) ^ (-w - 1) • f u =
          (Ioi (1 : ℝ)).indicator (fun t : ℝ => remainder a q t * (t : ℂ) ^ (-(w + 1))) u := by
      by_cases hu : u ∈ Ioi (1 : ℝ)
      · simp only [f, indicator_of_mem hu, smul_eq_mul, show -w - 1 = -(w + 1) by ring, mul_comm]
      · simp only [f, indicator_of_notMem hu, smul_zero]
    simp only [hind, setIntegral_indicator measurableSet_Ioi,
      inter_eq_right.mpr (Ioi_subset_Ioi (show (0 : ℝ) ≤ 1 by norm_num))]
  rw [heq]
  exact hdiff.comp s (differentiableAt_id.neg)

theorem seriesFormula : Spec.seriesFormula := by
  intro a q hq ha s hs
  have hshift : Function.Periodic (fun n => a (n + 1)) q := by
    intro n
    dsimp
    rw [show n + q + 1 = n + 1 + q by omega, ha (n + 1) (Nat.succ_pos n)]
  obtain ⟨B, _, hshift_bound⟩ := bound_of_periodic hq hshift
  have hbound (n : ℕ) (hn : 0 < n) : ‖a n‖ ≤ B := by
    simpa [Nat.sub_add_cancel hn] using hshift_bound (n - 1)
  have hsum : LSeriesSummable a s :=
    LSeriesSummable_of_bounded_of_one_lt_re (fun n hn => hbound n (Nat.pos_of_ne_zero hn)) hs
  refine ⟨hsum, ?_⟩
  have hO : (fun n : ℕ => ∑ k ∈ Icc 1 n, a k) =O[atTop] (fun n => (n : ℝ) ^ (1 : ℝ)) := by
    apply IsBigO.of_bound B
    refine Eventually.of_forall fun n => ?_
    calc
      ‖∑ k ∈ Icc 1 n, a k‖ ≤ ∑ k ∈ Icc 1 n, ‖a k‖ := norm_sum_le _ _
      _ ≤ ∑ _k ∈ Icc 1 n, B := sum_le_sum fun k hk => hbound k ((Finset.mem_Icc.mp hk).1)
      _ = B * ‖(n : ℝ) ^ (1 : ℝ)‖ := by
        simp [Nat.card_Icc, nsmul_eq_mul, mul_comm]
  rw [LSeries_eq_mul_integral a zero_le_one hs hsum hO]
  obtain ⟨_, _, hb⟩ := normalConvergence a q hq ha s.re (by linarith)
  have hk := (hb s le_rfl).1
  have hm : IntegrableOn (fun t : ℝ => periodMean a q * (t : ℂ) ^ (-s)) (Ioi 1) :=
    (integrableOn_Ioi_cpow_of_lt (by simpa using neg_lt_neg hs) zero_lt_one).const_mul _
  have hdecomp : (∫ t : ℝ in Ioi 1, (∑ k ∈ Icc 1 ⌊t⌋₊, a k) * (t : ℂ) ^ (-(s + 1))) =
      ∫ t : ℝ in Ioi 1, periodMean a q * (t : ℂ) ^ (-s) + kernel a q s t := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr (zero_lt_one.trans ht).ne'
    rw [show -s = 1 + -(s + 1) by ring, cpow_add 1 _ ht0, cpow_one]
    unfold kernel remainder partialSum initialSegment
    ring
  rw [hdecomp, integral_add hm hk, integral_const_mul,
    integral_Ioi_cpow_of_lt (by simpa using neg_lt_neg hs) zero_lt_one]
  simp only [ofReal_one, one_cpow, show -s + 1 = -(s - 1) by ring, neg_div_neg_eq]
  unfold continuation integralRemainder
  ring

private theorem character_periodic {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    PositivePeriodic (characterSequence χ) q := by
  intro n _
  simp [characterSequence]

private theorem sum_characterSequence {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    (∑ n ∈ initialSegment q, characterSequence χ n) = ∑ b : ZMod q, χ b := by
  rw [sum_initialSegment]
  let e := (ZMod.finEquiv q).toEquiv.trans (Equiv.addRight (1 : ZMod q))
  rw [← e.sum_comp (fun b => χ b), ← Fin.sum_univ_eq_sum_range (fun n => characterSequence χ (n + 1))]
  refine sum_congr rfl fun i _ => ?_
  have he : (ZMod.finEquiv q i).val = i.val := by
    cases q with
    | zero => exact Fin.elim0 i
    | succ q => rfl
  have hcast : (i.val : ZMod q) = ZMod.finEquiv q i :=
    he ▸ ZMod.natCast_zmod_val (ZMod.finEquiv q i)
  simp [e, characterSequence, hcast]

theorem nonprincipalMean : Spec.nonprincipalMean := by
  intro q _ χ hχ
  rw [periodMean, sum_characterSequence, MulChar.sum_eq_zero_of_ne_one hχ, zero_div]

theorem principalMean : Spec.principalMean := by
  intro q _
  classical
  refine ⟨(Fintype.card (ZMod q)ˣ : ℝ) / q, div_pos (Nat.cast_pos.mpr Fintype.card_pos)
    (Nat.cast_pos.mpr (NeZero.pos q)), ?_⟩
  rw [periodMean, sum_characterSequence, MulChar.sum_one_eq_card_units]
  push_cast
  rfl

private theorem eq_on_halfPlane {f g : ℂ → ℂ}
    (hf : ∀ s : ℂ, 0 < s.re → DifferentiableAt ℂ f s)
    (hg : ∀ s : ℂ, 0 < s.re → DifferentiableAt ℂ g s)
    (heq : ∀ s : ℂ, 1 < s.re → f s = g s) {s : ℂ} (hs : 0 < s.re) : f s = g s := by
  let U : Set ℂ := {s | 0 < s.re}
  have hU : IsOpen U := Complex.isOpen_re_gt 0
  have hc : IsPreconnected U :=
    (convex_halfSpace_gt Complex.reCLM.isLinear 0).isPreconnected
  have ha (f : ℂ → ℂ) (h : ∀ s : ℂ, 0 < s.re → DifferentiableAt ℂ f s) :
      AnalyticOnNhd ℂ f U := by
    exact (show DifferentiableOn ℂ f U from
      fun s hs => (h s hs).differentiableWithinAt).analyticOnNhd hU
  refine (ha f hf).eqOn_of_preconnected_of_eventuallyEq (ha g hg) hc
    (z₀ := 2) (by change (0 : ℝ) < (2 : ℂ).re; norm_num) ?_ hs
  have hn : {w : ℂ | 1 < w.re} ∈ 𝓝 (2 : ℂ) :=
    (Complex.isOpen_re_gt 1).mem_nhds (show (1 : ℝ) < (2 : ℂ).re by norm_num)
  filter_upwards [hn] with w hw using heq w hw

private def regularized (a : ℕ → ℂ) (q : ℕ) (s : ℂ) : ℂ :=
  periodMean a q * s + (s - 1) * (s * integralRemainder a q s)

private theorem regularized_eq {a : ℕ → ℂ} {q : ℕ} {s : ℂ} (hs : s ≠ 1) :
    regularized a q s = (s - 1) * continuation a q s := by
  unfold regularized continuation
  field_simp [sub_ne_zero.mpr hs]

private theorem regularized_diff {a : ℕ → ℂ} {q : ℕ}
    (hq : 0 < q) (ha : PositivePeriodic a q) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (regularized a q) s := by
  have hi := holomorphicIntegral a q hq ha s hs
  unfold regularized
  fun_prop

private theorem series_eq_LFunction {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (s : ℂ) (hs : 1 < s.re) : χ.LFunction s = continuation (characterSequence χ) q s := by
  rw [χ.LFunction_eq_LSeries hs]
  exact (seriesFormula _ q (NeZero.pos q) (character_periodic χ) s hs).2

theorem characterContinuation : Spec.characterContinuation := by
  intro q _ χ s hs hregular
  by_cases hχ : χ = 1
  · subst χ
    have hs1 : s ≠ 1 := hregular.resolve_right (not_not_intro rfl)
    let a := characterSequence (1 : DirichletCharacter ℂ q)
    have hupdate {w : ℂ} (hw : w ≠ 1) :
        DirichletCharacter.LFunctionTrivChar₁ q w =
          (w - 1) * (1 : DirichletCharacter ℂ q).LFunction w :=
      Function.update_of_ne hw _ _
    have heq : DirichletCharacter.LFunctionTrivChar₁ q s = regularized a q s := by
      refine eq_on_halfPlane (fun w _ =>
        (DirichletCharacter.differentiable_LFunctionTrivChar₁ q).differentiableAt)
        (fun w hw => regularized_diff (NeZero.pos q) (character_periodic _) hw)
        (fun w hw => ?_) hs
      have hw1 : w ≠ 1 := by rintro rfl; norm_num at hw
      rw [hupdate hw1, regularized_eq hw1, series_eq_LFunction _ w hw]
    rw [hupdate hs1, regularized_eq hs1] at heq
    exact mul_left_cancel₀ (sub_ne_zero.mpr hs1) heq
  · have hmean := nonprincipalMean χ hχ
    refine eq_on_halfPlane (fun w _ => χ.differentiableAt_LFunction w (.inr hχ))
      (fun w hw => ?_) (series_eq_LFunction χ) hs
    unfold continuation
    simp only [hmean, zero_mul, zero_div, zero_add]
    exact differentiableAt_id.mul
      (holomorphicIntegral _ q (NeZero.pos q) (character_periodic χ) w hw)

theorem principalSimplePole : Spec.principalSimplePole := by
  intro q _
  let a := characterSequence (1 : DirichletCharacter ℂ q)
  refine ⟨regularized a q, fun s hs => regularized_diff (NeZero.pos q) (character_periodic _) hs,
    fun s hs hs1 => ?_, by simp [regularized, a], ?_⟩
  · rw [regularized_eq hs1, characterContinuation (1 : DirichletCharacter ℂ q) s hs (.inl hs1)]
  · obtain ⟨m, hm, heq⟩ := principalMean q
    have : periodMean a q = (m : ℂ) := heq
    simpa [regularized, this] using hm.ne'

end
end LocalUniformity.ZPeriodic
