import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.LContinuation
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApParameterIntegrals
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Analysis.Complex.RemovableSingularity

open Complex Filter Finset MeasureTheory Set
open scoped Topology Asymptotics

namespace OrdinaryV89.LContinuation

open LContinuationSpec (periodMean characterDiscrepancy continuationKernel)

theorem seriesAgreement : LContinuationSpec.seriesAgreement := by
  intro q _ χ s hs
  exact χ.LFunction_eq_LSeries hs

theorem holomorphy : LContinuationSpec.holomorphy := by
  intro q _ χ s hs
  rcases hs with hs | hχ
  · have h : DifferentiableOn ℂ χ.LFunction ({1} : Set ℂ)ᶜ :=
      fun z hz ↦ (χ.differentiableAt_LFunction z (.inl hz)).differentiableWithinAt
    exact h.analyticOnNhd isOpen_compl_singleton s hs
  · exact (DirichletCharacter.differentiable_LFunction hχ).analyticAt s

theorem principalPole : LContinuationSpec.principalPole := by
  intro q _
  refine ⟨Finset.prod_ne_zero_iff.mpr (fun p hp ↦ ?_), DirichletCharacter.LFunctionTrivChar_residue_one⟩
  have h := (Nat.prime_of_mem_primeFactors hp).one_lt
  have hn : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have ho : (p : ℂ) ≠ 1 := by exact_mod_cast (show p ≠ 1 by omega)
  intro he
  exact ho (inv_eq_one.mp (sub_eq_zero.mp he).symm)

variable {q : ℕ} [NeZero q]

private theorem rangeNorm (χ : DirichletCharacter ℂ q) (m : ℕ) :
    ‖∑ i ∈ range m, characterSequence χ (i + 1)‖ ≤ (m : ℝ) := by
  calc
    _ ≤ ∑ i ∈ range m, ‖characterSequence χ (i + 1)‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ range m, (1 : ℝ) := sum_le_sum fun i _ ↦ χ.norm_le_one _
    _ = _ := by simp

private theorem prefix_eq_range (χ : DirichletCharacter ℂ q) (x : ℝ) :
    ∑ n ∈ prefixIndices x, characterSequence χ n =
      ∑ i ∈ range ⌊x⌋₊, characterSequence χ (i + 1) := by
  change ∑ n ∈ Icc 1 ⌊x⌋₊, characterSequence χ n = _
  rw [← Finset.Ico_succ_right_eq_Icc, sum_Ico_eq_sum_range]
  simp [Nat.add_comm]

private theorem norm_periodMean_le_one (χ : DirichletCharacter ℂ q) : ‖periodMean χ‖ ≤ 1 := by
  rw [periodMean, norm_div, Complex.norm_natCast, div_le_iff₀]
  · simpa using rangeNorm χ q
  · exact_mod_cast NeZero.pos q

theorem meanZero : LContinuationSpec.meanZero := by
  intro q _ χ hχ
  unfold periodMean
  have hq : (q : ZMod q) = 0 := ZMod.natCast_self q
  have hshift :
      (∑ n ∈ range q, characterSequence χ (n + 1)) =
        ∑ n ∈ range q, characterSequence χ n := by
    have hr := Finset.sum_range_succ' (characterSequence χ) q
    have hl := Finset.sum_range_succ (characterSequence χ) q
    have hval : characterSequence χ q = characterSequence χ 0 := by
      change χ (q : ZMod q) = χ ((0 : ℕ) : ZMod q)
      rw [Nat.cast_zero]
      rw [hq]
    rw [hval] at hl
    exact add_right_cancel (hr.symm.trans hl)
  rw [hshift, ← Fin.sum_univ_eq_sum_range]
  have hcast (i : Fin q) : ZMod.finEquiv q i = ((i : ℕ) : ZMod q) := by
    cases q with
    | zero => exact Fin.elim0 i
    | succ q => exact (ZMod.natCast_zmod_val (ZMod.finEquiv (q + 1) i)).symm
  simp_rw [show ∀ i : Fin q, characterSequence χ i = χ (ZMod.finEquiv q i)
    from fun i ↦ congrArg χ (hcast i).symm]
  have ht := (ZMod.finEquiv q).toEquiv.sum_comp (fun a ↦ χ a)
  change (∑ i : Fin q, χ (ZMod.finEquiv q i)) = ∑ a : ZMod q, χ a at ht
  rw [ht, χ.sum_eq_zero_of_ne_one hχ, zero_div]

private theorem periodSum (χ : DirichletCharacter ℂ q) (k : ℕ) :
    (∑ i ∈ range (k * q), characterSequence χ (i + 1)) =
      (k : ℂ) * ∑ i ∈ range q, characterSequence χ (i + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, sum_range_add, ih, Nat.cast_succ, add_mul, one_mul]
    congr 1
    apply sum_congr rfl
    intro i _
    change χ (((k * q + i + 1 : ℕ) : ZMod q)) = χ (((i + 1 : ℕ) : ZMod q))
    simp

theorem discrepancyBound : LContinuationSpec.discrepancyBound := by
  intro q _ χ x hx
  let n := ⌊x⌋₊
  let k := n / q
  let r := n % q
  have hn : n = k * q + r := by simpa [k, r, Nat.add_comm, Nat.mul_comm] using (Nat.mod_add_div n q).symm
  have hr : r < q := Nat.mod_lt _ (NeZero.pos q)
  have hnr : (n : ℝ) = (k : ℝ) * (q : ℝ) + (r : ℝ) := by exact_mod_cast hn
  have hrem0 : 0 ≤ x - (k : ℝ) * q := by
    have hf : (n : ℝ) ≤ x := Nat.floor_le (by linarith)
    linarith [Nat.cast_nonneg (α := ℝ) r]
  have hremq : x - (k : ℝ) * q ≤ q := by
    have hf : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
    have hrl : (r : ℝ) + 1 ≤ q := by exact_mod_cast hr
    linarith
  have hsum :
      (∑ i ∈ range n, characterSequence χ (i + 1)) =
        (k : ℂ) * (∑ i ∈ range q, characterSequence χ (i + 1)) +
          ∑ i ∈ range r, characterSequence χ (i + 1) := by
    conv_lhs => rw [hn, sum_range_add, periodSum]
    congr 1
    exact sum_congr rfl fun i _ ↦ by
      change χ (((k * q + i + 1 : ℕ) : ZMod q)) = χ (((i + 1 : ℕ) : ZMod q))
      simp
  have hb :
      periodMean χ * (q : ℂ) = ∑ i ∈ range q, characterSequence χ (i + 1) :=
    div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne q))
  rw [characterDiscrepancy, prefix_eq_range, show ⌊x⌋₊ = n from rfl, hsum, ← hb]
  have he :
      (k : ℂ) * (periodMean χ * (q : ℂ)) +
          (∑ i ∈ range r, characterSequence χ (i + 1)) - periodMean χ * (x : ℂ) =
        (∑ i ∈ range r, characterSequence χ (i + 1)) -
          periodMean χ * ((x - (k : ℝ) * q : ℝ) : ℂ) := by push_cast; ring
  rw [he]
  calc
    _ ≤ ‖∑ i ∈ range r, characterSequence χ (i + 1)‖ +
        ‖periodMean χ * ((x - (k : ℝ) * q : ℝ) : ℂ)‖ := norm_sub_le _ _
    _ ≤ (q : ℝ) + q := by
      apply add_le_add ((rangeNorm χ r).trans (by exact_mod_cast hr.le))
      rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg hrem0]
      exact (mul_le_mul_of_nonneg_right (norm_periodMean_le_one χ) hrem0).trans (by simpa only [one_mul] using hremq)
    _ = _ := by ring

private def rightHalfPlane : Set ℂ := {s | 0 < s.re}

private theorem isOpen_rightHalfPlane : IsOpen rightHalfPlane :=
  isOpen_lt continuous_const continuous_re

private theorem differentiable_kernel (χ : DirichletCharacter ℂ q) (x : ℝ) :
    DifferentiableOn ℂ (fun s ↦ continuationKernel χ s x) rightHalfPlane := by
  unfold continuationKernel
  apply DifferentiableOn.const_mul
  apply ((differentiableOn_id.add_const (1 : ℂ)).neg).const_cpow
  right
  intro s hs h
  have hs' : 0 < s.re := hs
  have hh := congrArg Complex.re h
  simp at hh
  linarith

private theorem measurable_kernel (χ : DirichletCharacter ℂ q) (s : ℂ) :
    Measurable (continuationKernel χ s) := by
  unfold continuationKernel characterDiscrepancy
  simp_rw [prefix_eq_range]
  have hf : Measurable fun n : ℕ ↦ ∑ i ∈ range n, characterSequence χ (i + 1) :=
    measurable_of_countable _
  have hc : Measurable fun x : ℝ ↦ (x : ℂ) := Complex.continuous_ofReal.measurable
  apply ((hf.comp Nat.measurable_floor).sub (measurable_const.mul hc)).mul
  change Measurable fun x : ℝ ↦ Complex.cpow (x : ℂ) (-(s + 1))
  unfold Complex.cpow
  exact Measurable.ite (hc (measurableSet_singleton 0)) measurable_const
    (Complex.continuous_exp.measurable.comp ((Complex.measurable_log.comp hc).mul_const _))

private noncomputable def majorant (q : ℕ) (a x : ℝ) : ℝ :=
  (2 * (q : ℝ)) * x ^ (-a - 1)

private theorem integrable_majorant (q : ℕ) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (majorant q a) (Ioi (1 : ℝ)) :=
  (integrableOn_Ioi_rpow_of_lt (by linarith : -a - 1 < -1) zero_lt_one).const_mul _

private theorem norm_kernel_le (χ : DirichletCharacter ℂ q) {a x : ℝ} {s : ℂ}
    (hs : a ≤ s.re) (hx : 1 ≤ x) :
    ‖continuationKernel χ s x‖ ≤ majorant q a x := by
  rw [continuationKernel, norm_mul,
    norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans_le hx)]
  apply mul_le_mul (discrepancyBound χ x hx) _ (Real.rpow_nonneg (by linarith) _)
    (by positivity)
  apply Real.rpow_le_rpow_of_exponent_le hx
  simp only [neg_re, add_re, one_re]
  linarith

private theorem exists_compact_lower_bound {K : Set ℂ}
    (hK : IsCompact K) (hKU : K ⊆ rightHalfPlane) :
    ∃ a : ℝ, 0 < a ∧ ∀ s ∈ K, a ≤ s.re := by
  rcases K.eq_empty_or_nonempty with rfl | hn
  · exact ⟨1, zero_lt_one, by simp⟩
  obtain ⟨s, hs, hmin⟩ := hK.exists_isMinOn hn continuous_re.continuousOn
  exact ⟨s.re, hKU hs, fun z hz ↦ hmin hz⟩

private theorem dominated_kernel (χ : DirichletCharacter ℂ q) {S : Set ℝ}
    (hS : MeasurableSet S) (hsub : S ⊆ Ioi 1) :
    ApParameterIntegralsSpec.LocallyDominated (volume.restrict S) rightHalfPlane
      (continuationKernel χ) := by
  intro K hK hKU
  obtain ⟨a, ha, hbound⟩ := exists_compact_lower_bound hK hKU
  refine ⟨majorant q a, (integrable_majorant q ha).mono_set hsub, ?_⟩
  rw [ae_restrict_iff' hS]
  exact Eventually.of_forall fun x hx z hz ↦ norm_kernel_le χ (hbound z hz) (hsub hx).le

private theorem holomorphic_kernel_integral (χ : DirichletCharacter ℂ q) {S : Set ℝ}
    (hS : MeasurableSet S) (hsub : S ⊆ Ioi 1) :
    (∀ s ∈ rightHalfPlane, IntegrableOn (continuationKernel χ s) S) ∧
    DifferentiableOn ℂ (fun s ↦ ∫ x in S, continuationKernel χ s x) rightHalfPlane :=
  ApParameterIntegrals.holomorphicIntegral isOpen_rightHalfPlane (differentiable_kernel χ)
    (fun s _ ↦ measurable_kernel χ s) (dominated_kernel χ hS hsub)

theorem integralDerivative : LContinuationSpec.integralDerivative := by
  intro q _ χ n s hs
  exact ApParameterIntegrals.iteratedDerivIntegral isOpen_rightHalfPlane
    (differentiable_kernel χ) (fun z _ ↦ measurable_kernel χ z)
    (dominated_kernel χ measurableSet_Ioi Subset.rfl) n s hs

theorem integralLocallyUniform : LContinuationSpec.integralLocallyUniform := by
  intro q _ χ n
  change TendstoLocallyUniformlyOn _ _ _ rightHalfPlane
  induction n with
  | zero =>
    simp only [iteratedDeriv_zero]
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_rightHalfPlane]
    intro K hKU hK
    obtain ⟨a, ha, hbound⟩ := exists_compact_lower_bound hK hKU
    have ht := tendsto_integral_Ioi_zero (μ := volume) (f := majorant q a)
      (tendsto_id : Tendsto (fun x : ℝ ↦ x) atTop atTop)
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [eventually_ge_atTop (1 : ℝ), ht (Iio_mem_nhds hε)] with R hR htail s hs
    have hi := (holomorphic_kernel_integral χ measurableSet_Ioi Subset.rfl).1 s (hKU hs)
    have hsub : Ioi R ⊆ Ioi (1 : ℝ) := Ioi_subset_Ioi hR
    have he := intervalIntegral.integral_interval_add_Ioi hi (hi.mono_set hsub)
    rw [intervalIntegral.integral_of_le hR] at he
    rw [dist_eq_norm, ← he, add_sub_cancel_left]
    refine lt_of_le_of_lt (norm_integral_le_of_norm_le
      ((integrable_majorant q ha).mono_set hsub) ?_) htail
    rw [ae_restrict_iff' measurableSet_Ioi]
    exact Eventually.of_forall fun x hx ↦ norm_kernel_le χ (hbound s hs) (hsub hx).le
  | succ n ih =>
    simp only [iteratedDeriv_succ]
    apply ih.deriv _ isOpen_rightHalfPlane
    exact Eventually.of_forall fun R ↦ by
      have h := (holomorphic_kernel_integral χ (measurableSet_Ioc (a := 1) (b := R))
        (fun _ hx ↦ hx.1)).2
      clear ih
      induction n with
      | zero => simpa only [iteratedDeriv_zero] using h
      | succ n hn =>
        rw [iteratedDeriv_succ]
        exact hn.deriv isOpen_rightHalfPlane

private theorem integralFormula_of_one_lt (χ : DirichletCharacter ℂ q) {s : ℂ}
    (hs : 1 < s.re) :
    χ.LFunction s = periodMean χ * s / (s - 1) +
      s * ∫ x in Ioi (1 : ℝ), continuationKernel χ s x := by
  have hO : (fun n : ℕ ↦ ∑ k ∈ Icc 1 n, ‖characterSequence χ k‖) =O[atTop]
      fun n ↦ (n : ℝ) ^ (1 : ℝ) := by
    apply Asymptotics.isBigO_of_le
    intro n
    rw [Real.rpow_one, Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (sum_nonneg fun _ _ ↦ norm_nonneg _)]
    calc
      _ ≤ ∑ _k ∈ Icc 1 n, (1 : ℝ) := sum_le_sum fun k _ ↦ χ.norm_le_one _
      _ = _ := by simp [Nat.card_Icc]
  rw [seriesAgreement χ s hs, LSeries_eq_mul_integral' _ zero_le_one hs hO]
  have hpow : (-s).re < -1 := by simpa using neg_lt_neg hs
  have hlin : IntegrableOn (fun x : ℝ ↦ periodMean χ * (x : ℂ) ^ (-s)) (Ioi 1) :=
    (integrableOn_Ioi_cpow_of_lt hpow zero_lt_one).const_mul _
  have hk := (holomorphic_kernel_integral χ measurableSet_Ioi Subset.rfl).1 s
    (show s ∈ rightHalfPlane from zero_lt_one.trans hs)
  have he :
      (∫ x in Ioi (1 : ℝ), (∑ k ∈ Icc 1 ⌊x⌋₊, characterSequence χ k) *
          (x : ℂ) ^ (-(s + 1))) =
        ∫ x in Ioi (1 : ℝ), periodMean χ * (x : ℂ) ^ (-s) + continuationKernel χ s x := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr (zero_lt_one.trans hx).ne'
    have hmul : (x : ℂ) * (x : ℂ) ^ (-(s + 1)) = (x : ℂ) ^ (-s) := by
      nth_rw 1 [← cpow_one (x : ℂ)]
      rw [← cpow_add _ _ hx0]
      congr 1
      ring
    change (∑ k ∈ Icc 1 ⌊x⌋₊, characterSequence χ k) * (x : ℂ) ^ (-(s + 1)) =
      periodMean χ * (x : ℂ) ^ (-s) +
        ((∑ k ∈ Icc 1 ⌊x⌋₊, characterSequence χ k) - periodMean χ * (x : ℂ)) *
          (x : ℂ) ^ (-(s + 1))
    rw [← hmul]
    ring
  rw [he, integral_add hlin hk, integral_const_mul, integral_Ioi_cpow_of_lt hpow zero_lt_one]
  push_cast
  rw [one_cpow, show -s + 1 = -(s - 1) by ring, div_neg, neg_div, neg_neg]
  ring

private theorem one_mem_rightHalfPlane : (1 : ℂ) ∈ rightHalfPlane := by
  simp [rightHalfPlane]

private theorem preconnected_rightHalfPlane : IsPreconnected rightHalfPlane :=
  ((convex_Ioi (0 : ℝ)).linear_preimage Complex.reCLM.toLinearMap).isPreconnected

private theorem eventually_series_domain :
    ∀ᶠ s : ℂ in 𝓝 (2 : ℂ), 1 < s.re :=
  (isOpen_lt continuous_const continuous_re).mem_nhds (by simp)

theorem integralFormula : LContinuationSpec.integralFormula := by
  intro q _ χ s hs hreg
  have hm : s ∈ rightHalfPlane := hs
  have h2 : (2 : ℂ) ∈ rightHalfPlane := by simp [rightHalfPlane]
  let J : ℂ → ℂ := fun z ↦ ∫ x in Ioi (1 : ℝ), continuationKernel χ z x
  have hJ : DifferentiableOn ℂ J rightHalfPlane :=
    (holomorphic_kernel_integral χ measurableSet_Ioi Subset.rfl).2
  by_cases hc : χ = 1
  · subst χ
    have hs1 : s ≠ 1 := hreg.resolve_right (not_not.mpr rfl)
    let f : ℂ → ℂ := fun z ↦ (z - 1) * DirichletCharacter.LFunctionTrivChar q z
    let b : ℂ := ∏ p ∈ q.primeFactors, (1 - (p : ℂ)⁻¹)
    let F := Function.update f 1 b
    let G : ℂ → ℂ := fun z ↦ periodMean (1 : DirichletCharacter ℂ q) * z +
      (z - 1) * z * J z
    have hFoff : Set.EqOn F f ({1} : Set ℂ)ᶜ := fun z hz ↦ Function.update_of_ne hz ..
    have hF : DifferentiableOn ℂ F rightHalfPlane := by
      apply (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
        (isOpen_rightHalfPlane.mem_nhds one_mem_rightHalfPlane)).mp
      constructor
      · refine DifferentiableOn.congr (f := f) (fun z hz ↦ ?_) (fun z hz ↦ hFoff hz.2)
        exact ((differentiableAt_id.sub_const _).mul
          (DirichletCharacter.differentiableAt_LFunction 1 z (.inl hz.2))).differentiableWithinAt
      · exact continuousAt_update_same.mpr DirichletCharacter.LFunctionTrivChar_residue_one
    have hG : DifferentiableOn ℂ G rightHalfPlane := by
      dsimp only [G]
      fun_prop
    have hEq := (hF.analyticOnNhd isOpen_rightHalfPlane).eqOn_of_preconnected_of_eventuallyEq
      (hG.analyticOnNhd isOpen_rightHalfPlane) preconnected_rightHalfPlane h2
      (eventually_series_domain.mono fun z hz ↦ by
        have hz1 : z ≠ 1 := by rintro rfl; simp at hz
        rw [hFoff hz1]
        dsimp only [f, G, DirichletCharacter.LFunctionTrivChar]
        rw [integralFormula_of_one_lt _ hz]
        change _ * (_ + z * J z) = _
        field_simp)
    have he := hEq hm
    rw [hFoff hs1] at he
    change (s - 1) * (1 : DirichletCharacter ℂ q).LFunction s =
      periodMean (1 : DirichletCharacter ℂ q) * s + (s - 1) * s * J s at he
    apply mul_left_cancel₀ (sub_ne_zero.mpr hs1)
    rw [he]
    field_simp
    ring
  · let G : ℂ → ℂ := fun z ↦ z * J z
    have hG : DifferentiableOn ℂ G rightHalfPlane := differentiableOn_id.mul hJ
    have hEq := ((DirichletCharacter.differentiable_LFunction hc).differentiableOn.analyticOnNhd
      isOpen_rightHalfPlane).eqOn_of_preconnected_of_eventuallyEq
      (hG.analyticOnNhd isOpen_rightHalfPlane) preconnected_rightHalfPlane h2
      (eventually_series_domain.mono fun z hz ↦ by
        rw [integralFormula_of_one_lt _ hz, meanZero χ hc]
        simp [G, J])
    rw [hEq hm, meanZero χ hc]
    simp [G, J]

end OrdinaryV89.LContinuation
