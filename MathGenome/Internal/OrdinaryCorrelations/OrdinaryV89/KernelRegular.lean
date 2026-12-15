import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.KernelRegular
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticMoment
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.KernelTransform
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticTrivial
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.Real.Pi.Bounds

import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticMoment
open Filter MeasureTheory
open scoped Topology ContDiff

namespace OrdinaryV89.KernelRegular

open KernelTransformSpec KernelRegularSpec

theorem exceptionCutoff_smooth_support {d : ℕ} (ψ : DirichletCharacter ℂ d) :
    ContDiff ℝ ∞ (exceptionCutoff ψ) ∧
      tsupport (exceptionCutoff ψ) ⊆ Set.Icc (-3) 3 := by
  classical
  by_cases h : (⟨d, ψ⟩ : Σ n : ℕ, DirichletCharacter ℂ n) ∈ sexticExceptionalCharacters
  · rw [exceptionCutoff, ite_eq_left h]
    refine ⟨exceptionBump.contDiff, ?_⟩
    rw [exceptionBump.tsupport_eq]
    intro x hx
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hx
    exact abs_le.mp hx
  · rw [exceptionCutoff, ite_eq_right h]
    exact ⟨contDiff_const, by simp [tsupport]⟩

private theorem cutoff_mem_Icc {d : ℕ} (ψ : DirichletCharacter ℂ d) (v : ℝ) :
    exceptionCutoff ψ v ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  unfold exceptionCutoff
  split
  · exact ⟨exceptionBump.nonneg, exceptionBump.le_one⟩
  · exact ⟨le_rfl, zero_le_one⟩

private theorem cutoff_one_of_exception {d : ℕ} {ψ : DirichletCharacter ℂ d} {v : ℝ}
    (he : sexticExceptional ψ v) : exceptionCutoff ψ v = 1 := by
  classical
  rw [exceptionCutoff, ite_eq_left he.1]
  apply exceptionBump.one_of_mem_closedBall
  simpa [Metric.mem_closedBall, Real.dist_eq, exceptionBump] using he.2

private theorem coefficient_measurable {d : ℕ} [NeZero d] (ψ : DirichletCharacter ℂ d)
    (m : ℕ) : Measurable (fun v : ℝ => sexticCoefficient ψ v m) := by
  unfold sexticCoefficient
  refine Measurable.div (Measurable.tsum fun pa => ?_) measurable_const
  apply Continuous.measurable
  unfold sexticCoefficientTerm LocalUniformity.archimedeanTwist
  fun_prop

private theorem shifted_height {q d : ℕ} [NeZero q] [NeZero d]
    (ψ : DirichletCharacter ℂ d) (hψ : ψ.IsPrimitive) (hd : d ∣ q)
    {P w t : ℝ} (hP : 0 ≤ P) (ht : |t| ≤ P) :
    Real.log (sexticHeight ψ (w + t)) ≤
      Real.log (2 * (q : ℝ) * (3 + |w|)) + Real.log (1 + P) := by
  have hdq : (d : ℝ) ≤ q := by
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q)) hd
  have hf : 3 + |w + t| ≤ (3 + |w|) * (1 + P) := by
    have htriangle := abs_add_le w t
    nlinarith [abs_nonneg w, mul_nonneg (abs_nonneg w) hP]
  have hdpos : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have hqpos : (0 : ℝ) < q := hdpos.trans_le hdq
  have hx : 0 < (2 * (d : ℝ)) * (3 + |w + t|) := by positivity
  rw [sexticHeight, show ψ.conductor = d from hψ,
    ← Real.log_mul (by positivity : 2 * (q : ℝ) * (3 + |w|) ≠ 0)
      (by positivity : 1 + P ≠ 0)]
  apply Real.log_le_log hx
  calc
    2 * (d : ℝ) * (3 + |w + t|) ≤ 2 * (q : ℝ) * (3 + |w + t|) := by gcongr
    _ ≤ 2 * (q : ℝ) * ((3 + |w|) * (1 + P)) := by gcongr
    _ = _ := by ring

/-- The gap between the two exponents absorbs both the shift in height and the floor. -/
private theorem eventual_height_margin :
    ∀ᶠ P : ℝ in atTop,
      P ^ (8 * rho0) + Real.log (1 + P) ≤
        Real.exp ((1 / 10 ^ 7 : ℝ) * (⌊Real.log P⌋₊ : ℝ)) := by
  let α : ℝ := 1 / 10 ^ 7
  let β : ℝ := 8 * rho0
  have hα : 0 < α := by norm_num [α]
  have hgap : 0 < α - β := by norm_num [α, β, rho0]
  have hlog : Tendsto Real.log atTop atTop := Real.tendsto_log_atTop
  have hsmallExp : ∀ᶠ y : ℝ in atTop,
      Real.exp (-(α - β) * y) < 1 / 4 := by
    have ht := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 (α - β) hgap
    simpa only [Real.rpow_zero, one_mul, neg_mul] using
      (ht.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 4))
  have hsmallLin : ∀ᶠ y : ℝ in atTop, y * Real.exp (-α * y) < 1 / 8 := by
    have ht := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 α hα
    simpa only [Real.rpow_one, neg_mul] using
      (ht.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 8))
  filter_upwards [hlog.eventually hsmallExp, hlog.eventually hsmallLin,
    hlog.eventually (eventually_ge_atTop (1 : ℝ)), eventually_ge_atTop (1 : ℝ)]
    with P hexp hlin hy hP
  let y := Real.log P
  change Real.exp (-(α - β) * y) < 1 / 4 at hexp
  change y * Real.exp (-α * y) < 1 / 8 at hlin
  change 1 ≤ y at hy
  have hExp : P ^ β ≤ (1 / 4) * Real.exp (α * y) := by
    rw [Real.rpow_def_of_pos (by positivity : 0 < P)]
    have h := mul_le_mul_of_nonneg_right hexp.le (Real.exp_pos (α * y)).le
    rw [← Real.exp_add] at h
    rw [show -(α - β) * y + α * y = y * β by ring] at h
    exact h
  have hLin : y ≤ (1 / 8) * Real.exp (α * y) := by
    have h := mul_le_mul_of_nonneg_right hlin.le (Real.exp_pos (α * y)).le
    rwa [mul_assoc, ← Real.exp_add, show -α * y + α * y = 0 by ring,
      Real.exp_zero, mul_one] at h
  have hlogAdd : Real.log (1 + P) ≤ 2 * y := by
    calc
      Real.log (1 + P) ≤ Real.log (2 * P) := Real.log_le_log (by positivity) (by linarith)
      _ = Real.log 2 + y := Real.log_mul (by norm_num) (by positivity)
      _ ≤ 2 * y := by linarith [Real.log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ))]
  have hFloor : α * y - α ≤ α * (⌊y⌋₊ : ℝ) := by
    have hh := Nat.lt_floor_add_one y
    nlinarith [mul_nonneg hα.le (sub_nonneg.mpr hh.le)]
  have hHalf : (1 / 2) ≤ Real.exp (-α) := by
    have h := Real.add_one_le_exp (-α)
    norm_num [α] at h ⊢
    linarith
  calc
    P ^ β + Real.log (1 + P) ≤ (1 / 2) * Real.exp (α * y) := by linarith
    _ ≤ Real.exp (-α) * Real.exp (α * y) :=
      mul_le_mul_of_nonneg_right hHalf (Real.exp_pos _).le
    _ ≤ Real.exp (α * (⌊y⌋₊ : ℝ)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      linarith


private noncomputable def decayWeight (t : ℝ) : ℝ := ((1 + |t|) ^ 2)⁻¹

private theorem decayWeight_nonneg (t : ℝ) : 0 ≤ decayWeight t := by
  unfold decayWeight
  positivity

private theorem decayWeight_integrable : Integrable decayWeight := by
  have h := integrable_one_add_norm (μ := volume) (E := ℝ) (r := 2) (by simp)
  refine h.congr (Eventually.of_forall fun t => ?_)
  simp [decayWeight, Real.norm_eq_abs, Real.rpow_neg (by positivity : 0 ≤ 1 + |t|)]

private theorem norm_one_sub_cutoff {d : ℕ} (ψ : DirichletCharacter ℂ d) (v : ℝ) :
    ‖1 - (exceptionCutoff ψ v : ℂ)‖ ≤ 1 := by
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr (cutoff_mem_Icc ψ v).2)]
  linarith [(cutoff_mem_Icc ψ v).1]

private theorem integrand_measurable {Φ : ℝ → ℂ} {P : ℝ}
    (hW : Continuous (transform Φ P)) {d : ℕ} [NeZero d]
    (ψ : DirichletCharacter ℂ d) (w : ℝ) :
    Measurable (integrand Φ P ψ w) := by
  have hB := (coefficient_measurable ψ ⌊Real.log P⌋₊).comp
    (measurable_const.add measurable_id : Measurable (fun t : ℝ => w + t))
  have hh := (exceptionCutoff_smooth_support ψ).1.continuous
  unfold integrand
  exact ((hW.measurable.mul (by fun_prop)).mul hB).mul (by fun_prop)

theorem regular_bound_conditional (moment : SexticMoment.Spec.primePowerCoefficients) :
    regularBoundStatement := by
  obtain ⟨m₀, hm₀, hmoment⟩ := moment
  obtain ⟨F, PF, hF, _, hfactor⟩ := KernelTransform.factorBound
  obtain ⟨T, hT, htrivial⟩ := sexticCoefficient_principal_bound
  obtain ⟨PH, hheight⟩ := eventually_atTop.mp eventual_height_margin
  intro Φ hΦ
  obtain ⟨hsmooth, hdecay⟩ := KernelTransform.transformBounds Φ hΦ
  obtain ⟨C₂, hC₂, hdecay₂⟩ := hdecay 0 2
  obtain ⟨C₇, hC₇, hdecay₇⟩ := hdecay 0 7
  let H : ℝ := ∫ t : ℝ, decayWeight t
  have hH : 0 ≤ H := integral_nonneg decayWeight_nonneg
  refine ⟨1 + (F * H) * (C₂ + C₇ * T),
    max 2 (max (Real.exp 4) (max PF (max PH (Real.exp m₀)))), by positivity,
    le_max_left .., ?_⟩
  intro P hP q d _ _ χ ψ hprim hd _ w hw
  simp only [max_le_iff] at hP
  obtain ⟨h2P, h4P, hFP, hHP, hmP⟩ := hP
  have hPpos : 0 < P := by positivity
  let m := ⌊Real.log P⌋₊
  have hlog : 0 ≤ Real.log P := Real.log_nonneg (by linarith)
  have hm : m₀ ≤ m := Nat.le_floor ((Real.le_log_iff_exp_le hPpos).mpr hmP)
  have hm1 : 1 ≤ m := hm₀.trans hm
  have hmReal : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hm_le_P : (m : ℝ) ≤ P :=
    (Nat.floor_le hlog).trans (by linarith [Real.log_le_sub_one_of_pos hPpos])
  let e : ℝ := Real.exp (-(5 / 10 ^ 7 : ℝ) * m)
  let D : ℝ := C₂ * e + C₇ * T / P ^ 5
  have he : 0 < e := Real.exp_pos _
  have hleft : 0 ≤ C₂ * e := by positivity
  have hright : 0 ≤ C₇ * T / P ^ 5 := by positivity
  have hpoint : ∀ t : ℝ, ‖integrand Φ P ψ w t‖ ≤ D * decayWeight t := by
    intro t
    let a := 1 + |t|
    have ha : 0 < a := by dsimp [a]; positivity
    have hW₂ : ‖transform Φ P t‖ ≤ C₂ * decayWeight t := by
      rw [decayWeight, ← div_eq_mul_inv]
      apply (le_div_iff₀ (pow_pos ha 2)).mpr
      simpa [a, mul_comm] using hdecay₂ P h4P t
    have hW₇ (ht : P < |t|) : ‖transform Φ P t‖ ≤ (C₇ / P ^ 5) * decayWeight t := by
      have hPa : P ^ 5 ≤ a ^ 5 := by
        have : P ≤ a := by dsimp [a]; linarith
        gcongr
      have h := hdecay₇ P h4P t
      simp only [iteratedDeriv_zero] at h
      change a ^ 7 * ‖transform Φ P t‖ ≤ C₇ at h
      unfold decayWeight
      rw [div_mul_eq_mul_div, ← div_eq_mul_inv, div_div]
      refine (le_div_iff₀ (by positivity)).mpr ?_
      calc
        ‖transform Φ P t‖ * (a ^ 2 * P ^ 5) ≤
            ‖transform Φ P t‖ * (a ^ 2 * a ^ 5) := by gcongr
        _ = a ^ 7 * ‖transform Φ P t‖ := by ring
        _ ≤ C₇ := h
    have hnorm : ‖integrand Φ P ψ w t‖ ≤
        ‖transform Φ P t‖ * ‖sexticCoefficient ψ (w + t) m‖ := by
      simp only [integrand, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact mul_le_of_le_one_right (by positivity) (norm_one_sub_cutoff ψ (w + t))
    -- Inside the height range, the cutoff makes the exceptional integrand vanish.
    by_cases ht : |t| ≤ P
    · have hheight' := (shifted_height ψ hprim hd hPpos.le ht).trans
          ((add_le_add hw le_rfl).trans (hheight P hHP))
      by_cases hexc : sexticExceptional ψ (w + t)
      · simpa [integrand, cutoff_one_of_exception hexc] using
          (show 0 ≤ D * decayWeight t from
            mul_nonneg (add_nonneg hleft hright) (decayWeight_nonneg t))
      · have hB : ‖sexticCoefficient ψ (w + t) m‖ ≤ e :=
          hmoment m hm ψ (w + t) hprim hexc hheight'
        calc
          _ ≤ (C₂ * decayWeight t) * e :=
            hnorm.trans (mul_le_mul hW₂ hB (norm_nonneg _)
              (mul_nonneg hC₂.le (decayWeight_nonneg t)))
          _ = (C₂ * e) * decayWeight t := by ring
          _ ≤ D * decayWeight t :=
            mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hright)
              (decayWeight_nonneg t)
    -- Outside the height range, five powers of Fourier decay are available
    -- in addition to the integrable weight.
    · have hB : ‖sexticCoefficient ψ (w + t) m‖ ≤ T :=
        (norm_sexticCoefficient_le_principal ψ (w + t) m hm1).trans
          ((htrivial m hm1).trans (div_le_self hT.le hmReal))
      calc
        _ ≤ ((C₇ / P ^ 5) * decayWeight t) * T :=
          hnorm.trans (mul_le_mul (hW₇ (lt_of_not_ge ht)) hB (norm_nonneg _)
            (mul_nonneg (div_nonneg hC₇.le (by positivity)) (decayWeight_nonneg t)))
        _ = (C₇ * T / P ^ 5) * decayWeight t := by ring
        _ ≤ D * decayWeight t :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hleft)
            (decayWeight_nonneg t)
  have hg := decayWeight_integrable.const_mul D
  have hmeas := integrand_measurable (hsmooth P h4P).continuous ψ w
  refine ⟨hg.mono' hmeas.aestronglyMeasurable (Eventually.of_forall hpoint), ?_⟩
  have hInt := norm_integral_le_of_norm_le hg (Eventually.of_forall hpoint)
  rw [integral_const_mul] at hInt
  have hFnonneg : 0 ≤ factor P := by unfold factor; positivity
  have hfac : factor P / (2 * Real.pi) ≤ F * P * (m : ℝ) ^ (3 / 2 : ℝ) :=
    (div_le_self hFnonneg (by linarith [Real.pi_gt_three])).trans (hfactor P hFP)
  have hm_pow : (m : ℝ) ^ (3 / 2 : ℝ) ≤ P ^ 2 := by
    rw [← Real.rpow_two]
    exact (Real.rpow_le_rpow_of_exponent_le hmReal (by norm_num)).trans
      (Real.rpow_le_rpow (by positivity) hm_le_P (by norm_num))
  have htail :
      P * (m : ℝ) ^ (3 / 2 : ℝ) / P ^ 5 ≤ P ^ (-2 : ℤ) := by
    calc
      _ ≤ P * P ^ 2 / P ^ 5 := by gcongr
      _ = P ^ (-2 : ℤ) := by
        rw [zpow_neg, zpow_ofNat]
        field_simp
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  change _ ≤ (1 + (F * H) * (C₂ + C₇ * T)) *
    (P ^ (-2 : ℤ) + P * (m : ℝ) ^ (3 / 2 : ℝ) * e)
  calc
    _ ≤ (F * P * (m : ℝ) ^ (3 / 2 : ℝ)) * (D * H) :=
      mul_le_mul hfac hInt (norm_nonneg _) (by positivity)
    _ = (F * H) *
        (C₂ * (P * (m : ℝ) ^ (3 / 2 : ℝ) * e) +
          (C₇ * T) * (P * (m : ℝ) ^ (3 / 2 : ℝ) / P ^ 5)) := by
      dsimp [D]
      ring
    _ ≤ (F * H) *
        ((C₂ + C₇ * T) * (P ^ (-2 : ℤ) + P * (m : ℝ) ^ (3 / 2 : ℝ) * e)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      calc
        _ ≤ C₂ * (P * (m : ℝ) ^ (3 / 2 : ℝ) * e) +
            (C₇ * T) * P ^ (-2 : ℤ) := by gcongr
        _ ≤ _ := by
          nlinarith only [mul_nonneg hC₂.le (show 0 ≤ P ^ (-2 : ℤ) by positivity),
            mul_nonneg (mul_nonneg hC₇.le hT.le)
              (show 0 ≤ P * (m : ℝ) ^ (3 / 2 : ℝ) * e by positivity)]
    _ ≤ _ := by
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right (by linarith)
      positivity

end OrdinaryV89.KernelRegular

theorem _root_.«OrdinaryV89».«KernelRegular».«regular_bound» : _root_.«OrdinaryV89».«KernelRegularSpec».«regularBoundStatement» :=
  @_root_.«OrdinaryV89».«KernelRegular».«regular_bound_conditional» (@_root_.«OrdinaryV89».«SexticMoment».«prime_power_coefficients»)
