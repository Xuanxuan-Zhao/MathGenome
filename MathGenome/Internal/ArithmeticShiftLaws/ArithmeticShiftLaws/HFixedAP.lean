import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.HFixedAP
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.HKernel
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.HSmoothing

open Filter MeasureTheory Set
open scoped Asymptotics Topology

namespace ArithmeticShiftLaws.HFixedAP

open HLaplace.Spec (normalizedPsi)
open HProgression.Spec (progressionConstant)

private theorem profile_shift_le {Q : ℕ} (b : ZMod Q) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) :
    Real.exp (-(t - s)) * normalizedPsi b s ≤ normalizedPsi b t := by
  have ht := hs.trans hst
  have hψ : Monotone (HProgression.Spec.progressionPsi b) :=
    HProgression.progressionPsi_monotone b
  simp only [normalizedPsi, ite_eq_left hs, ite_eq_left ht, ← mul_assoc, ← Real.exp_add]
  rw [show -(t - s) + -s = -t by ring]
  exact mul_le_mul_of_nonneg_left
    (hψ (Real.exp_le_exp.mpr hst)) (Real.exp_pos _).le

private theorem profile_mul_integrable {Q : ℕ} (b : ZMod Q)
    {K : ℝ → ℝ} (hK : IsSmoothingKernel K) (T : ℝ) :
    Integrable (fun v ↦ normalizedPsi b (T + v) * K v) := by
  obtain ⟨hm, hb⟩ := HLaplace.normalizedPsi_bounds b
  apply (hK.2.1.norm.const_mul (Real.log 4 + 4)).mono'
  · exact ((hm.comp (continuous_const.add continuous_id).measurable).mul
      hK.1.measurable).aestronglyMeasurable
  · exact Eventually.of_forall fun v ↦ by
      rw [norm_mul, Real.norm_of_nonneg (hb _).1]
      exact mul_le_mul_of_nonneg_right (hb _).2 (norm_nonneg _)

private theorem forward_average {Q : ℕ} (b : ZMod Q)
    {K : ℝ → ℝ} (hK : IsSmoothingKernel K) {η ε T : ℝ} (hT : 0 ≤ T)
    (htail : (∫ v in (Icc 0 η)ᶜ, K v) < ε) :
    Real.exp (-η) * (1 - ε) * normalizedPsi b T ≤
      ∫ v, normalizedPsi b (T + v) * K v := by
  have hb := (HLaplace.normalizedPsi_bounds b).2
  have hKint := hK.2.1
  have hKpos := hK.2.2.1
  have hmass := hK.2.2.2.1
  have hprod := profile_mul_integrable b hK T
  rw [setIntegral_compl measurableSet_Icc hKint, hmass] at htail
  calc
    Real.exp (-η) * (1 - ε) * normalizedPsi b T =
        (Real.exp (-η) * normalizedPsi b T) * (1 - ε) := by ring
    _ ≤ (Real.exp (-η) * normalizedPsi b T) * (∫ v in Icc 0 η, K v) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (Real.exp_pos _).le (hb _).1)
    _ = ∫ v in Icc 0 η, (Real.exp (-η) * normalizedPsi b T) * K v := by
      rw [integral_const_mul]
    _ ≤ ∫ v in Icc 0 η, normalizedPsi b (T + v) * K v := by
      refine setIntegral_mono_on (hKint.const_mul _).integrableOn hprod.integrableOn
        measurableSet_Icc fun v hv ↦ ?_
      apply mul_le_mul_of_nonneg_right _ (hKpos v)
      have hexp : Real.exp (-η) ≤ Real.exp (-v) := Real.exp_le_exp.mpr (neg_le_neg hv.2)
      refine (mul_le_mul_of_nonneg_right hexp (hb _).1).trans ?_
      simpa only [add_sub_cancel_left] using
        profile_shift_le b hT (le_add_of_nonneg_right hv.1)
    _ ≤ ∫ v, normalizedPsi b (T + v) * K v :=
      setIntegral_le_integral hprod (Eventually.of_forall fun v ↦ mul_nonneg (hb _).1 (hKpos v))

private theorem backward_average {Q : ℕ} (b : ZMod Q)
    {K : ℝ → ℝ} (hK : IsSmoothingKernel K) {η ε T : ℝ} (hT : η ≤ T)
    (htail : (∫ v in (Icc (-η) 0)ᶜ, K v) < ε) :
    (∫ v, normalizedPsi b (T + v) * K v) ≤
      Real.exp η * normalizedPsi b T + (Real.log 4 + 4) * ε := by
  let M := Real.log 4 + 4
  have hb := (HLaplace.normalizedPsi_bounds b).2
  have hM : 0 ≤ M := (hb 0).1.trans (hb 0).2
  have hKint := hK.2.1
  have hKpos := hK.2.2.1
  have hmass := hK.2.2.2.1
  have hprod := profile_mul_integrable b hK T
  let s : Set ℝ := Icc (-η) 0
  have hs : MeasurableSet s := measurableSet_Icc
  have hinside : (∫ v in s, normalizedPsi b (T + v) * K v) ≤
      Real.exp η * normalizedPsi b T := calc
    _ ≤ ∫ v in s, (Real.exp η * normalizedPsi b T) * K v := by
      refine setIntegral_mono_on hprod.integrableOn (hKint.const_mul _).integrableOn hs
        fun v hv ↦ mul_le_mul_of_nonneg_right ?_ (hKpos v)
      have hshift := profile_shift_le b (s := T + v) (t := T)
        (by have hv' : -η ≤ v := hv.1; linarith) (add_le_of_nonpos_right hv.2)
      rw [show -(T - (T + v)) = v by ring] at hshift
      have hcancel := mul_le_mul_of_nonneg_left hshift (Real.exp_pos (-v)).le
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hcancel
      exact hcancel.trans
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by have := hv.1; linarith)) (hb _).1)
    _ = (Real.exp η * normalizedPsi b T) * (∫ v in s, K v) := integral_const_mul _ _
    _ ≤ Real.exp η * normalizedPsi b T := by
      have hle := setIntegral_le_integral (s := s) hKint (Eventually.of_forall hKpos)
      rw [hmass] at hle
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hle (mul_nonneg (Real.exp_pos _).le (hb _).1)
  have houtside : (∫ v in sᶜ, normalizedPsi b (T + v) * K v) ≤ M * ε := calc
    _ ≤ ∫ v in sᶜ, M * K v := by
      refine setIntegral_mono_on hprod.integrableOn (hKint.const_mul M).integrableOn hs.compl
        fun v _ ↦ mul_le_mul_of_nonneg_right (hb _).2 (hKpos v)
    _ = M * (∫ v in sᶜ, K v) := integral_const_mul _ _
    _ ≤ M * ε := mul_le_mul_of_nonneg_left htail.le hM
  rw [← integral_add_compl hs hprod]
  exact add_le_add hinside houtside

private theorem profile_tendsto {Q : ℕ} [NeZero Q] (b : ZMod Q) (hb : IsUnit b) :
    Tendsto (normalizedPsi b) atTop (𝓝 (progressionConstant Q)) := by
  let c := progressionConstant Q
  let M := Real.log 4 + 4
  have hzero : Tendsto (fun s : ℝ ↦ s) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    nhdsWithin_le_nhds
  have hpos : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), 0 < s := self_mem_nhdsWithin
  have hsmall : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), s < 1 :=
    hzero.eventually (gt_mem_nhds (by norm_num))
  have hexp : Tendsto Real.exp (𝓝[>] (0 : ℝ)) (𝓝 1) :=
    Real.tendsto_exp_nhds_zero_nhds_one.comp hzero
  have hnegexp : Tendsto (fun s : ℝ ↦ Real.exp (-s)) (𝓝[>] (0 : ℝ)) (𝓝 1) :=
    Real.tendsto_exp_nhds_zero_nhds_one.comp (by simpa using hzero.neg)
  rw [tendsto_order]
  constructor
  · intro l hl
    have hlim : Tendsto (fun s : ℝ ↦ Real.exp s * l + M * s) (𝓝[>] (0 : ℝ)) (𝓝 l) := by
      simpa using (hexp.mul_const l).add (hzero.const_mul M)
    obtain ⟨δ, hδ, hδl⟩ := (hpos.and (hlim.eventually (gt_mem_nhds hl))).exists
    obtain ⟨a, _, hK, htail⟩ := (exists_oneSided_sincSquaredKernel δ δ hδ hδ).2
    have havg := HSmoothing.smoothing_limit b hb _ hK
    have hT : ∀ᶠ T : ℝ in atTop, δ ≤ T := eventually_ge_atTop δ
    filter_upwards [hT, havg.eventually (lt_mem_nhds hδl)] with T hT hlt
    have hcompare := backward_average b hK hT htail
    apply lt_of_mul_lt_mul_left (a := Real.exp δ) _ (Real.exp_pos _).le
    linarith
  · intro u hu
    have hlim : Tendsto (fun s : ℝ ↦ Real.exp (-s) * (1 - s) * u)
        (𝓝[>] (0 : ℝ)) (𝓝 u) := by
      simpa using (hnegexp.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hzero)).mul_const u
    obtain ⟨δ, ⟨hδ, hδone⟩, hδu⟩ :=
      ((hpos.and hsmall).and (hlim.eventually (lt_mem_nhds hu))).exists
    obtain ⟨a, _, hK, htail⟩ := (exists_oneSided_sincSquaredKernel δ δ hδ hδ).1
    have havg := HSmoothing.smoothing_limit b hb _ hK
    have hT : ∀ᶠ T : ℝ in atTop, 0 ≤ T := eventually_ge_atTop 0
    filter_upwards [hT, havg.eventually (gt_mem_nhds hδu)] with T hT hlt
    have hcompare := forward_average b hK hT htail
    exact lt_of_mul_lt_mul_left (hcompare.trans_lt hlt)
      (mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr hδone.le))

theorem fixed_progression : Spec.FixedProgression := by
  intro Q hQ b hb
  have hφ : (0 : ℝ) < Nat.totient Q :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hQ.out))
  have hlim := ((profile_tendsto b hb).comp Real.tendsto_log_atTop).mul_const
    (Nat.totient Q : ℝ)
  have hmain : progressionConstant Q * (Nat.totient Q : ℝ) = 1 := by
    exact div_mul_cancel₀ 1 hφ.ne'
  rw [hmain] at hlim
  apply Asymptotics.isEquivalent_of_tendsto_one
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hx' : 0 < x := zero_lt_one.trans_le hx
  change normalizedPsi b (Real.log x) * (Nat.totient Q : ℝ) =
    HProgression.Spec.progressionPsi b x / (x / (Nat.totient Q : ℝ))
  rw [normalizedPsi, ite_eq_left (Real.log_nonneg hx), Real.exp_neg, Real.exp_log hx', div_div_eq_mul_div]
  ring

theorem fixed_progression_int : Spec.FixedProgressionInt := by
  intro Q hQ b hb
  let : NeZero Q := ⟨Nat.ne_of_gt hQ⟩
  exact fixed_progression (b : ZMod Q) ((ZMod.coe_int_isUnit_iff_isCoprime b Q).mpr hb.symm)

end ArithmeticShiftLaws.HFixedAP
