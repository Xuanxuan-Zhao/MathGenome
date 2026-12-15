import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticTrivial
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticAbsolute
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.PrimeCounts
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CharacterDefs
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.NumberTheory.AbelSummation
import Batteries.Tactic.OpenPrivate

open MeasureTheory Set Real
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)
open private twist_norm from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticAbsolute

namespace OrdinaryV89

private noncomputable def weight (m : ℕ) (x : ℝ) : ℝ :=
  log x ^ (m - 1) / ((m.factorial : ℝ) * x ^ 2)

private theorem weight_nonneg (m : ℕ) {x : ℝ} (hx : 1 ≤ x) : 0 ≤ weight m x := by
  unfold weight
  exact div_nonneg (pow_nonneg (log_nonneg hx) _) (by positivity)

private noncomputable def mangoldtWeight (m n : ℕ) : ℝ := weight m n * vonMangoldt n

private theorem mangoldtWeight_nonneg (m n : ℕ) : 0 ≤ mangoldtWeight m n := by
  cases n with
  | zero => simp [mangoldtWeight]
  | succ n =>
    exact mul_nonneg (weight_nonneg m (by exact_mod_cast (Nat.succ_pos n : 1 ≤ n.succ)))
      vonMangoldt_nonneg

private theorem vonMangoldtTerm_eq (q : ℕ) [NeZero q] (ψ : DirichletCharacter ℂ q)
    (v : ℝ) (m n : ℕ) :
    sexticVonMangoldtTerm ψ v m n =
      characterSequence ψ n * LocalUniformity.archimedeanTwist v n * (mangoldtWeight m n : ℂ) := by
  simp only [sexticVonMangoldtTerm, mangoldtWeight, weight,
    div_eq_mul_inv, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow,
    Complex.ofReal_natCast]
  ring

private theorem coefficient_tsum {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q)
    (v : ℝ) (m : ℕ) (hm : 1 ≤ m) :
    sexticCoefficient ψ v m = ∑' n, sexticVonMangoldtTerm ψ v m n := by
  rw [(sexticCoefficient_vonMangoldt ψ v m hm).2]
  apply tsum_subtype_eq_of_support_subset
  intro n hn
  change 2 ≤ n
  by_contra! h
  have hn' : n = 0 ∨ n = 1 := by omega
  rcases hn' with rfl | rfl <;> simp_all [Function.mem_support, sexticVonMangoldtTerm]

private theorem principal_term (m n : ℕ) :
    sexticVonMangoldtTerm (1 : DirichletCharacter ℂ 1) 0 m n = (mangoldtWeight m n : ℂ) := by
  rw [vonMangoldtTerm_eq, characterSequence_mod_one]
  simp [LocalUniformity.archimedeanTwist]

private theorem principal_re (m : ℕ) (hm : 1 ≤ m) :
    (sexticCoefficient (1 : DirichletCharacter ℂ 1) 0 m).re = ∑' n, mangoldtWeight m n := by
  rw [coefficient_tsum _ _ _ hm]
  simp only [principal_term, ← Complex.ofReal_tsum, Complex.ofReal_re]

theorem norm_sexticCoefficient_le_principal : SexticTrivialSpec.normLePrincipalStatement := by
  intro q _ ψ v m hm
  rw [coefficient_tsum ψ v m hm, principal_re m hm]
  have hs := (sexticCoefficient_vonMangoldt ψ v m hm).1
  have hp := (sexticCoefficient_vonMangoldt (1 : DirichletCharacter ℂ 1) 0 m hm).1
  simp only [principal_term, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (mangoldtWeight_nonneg _ _)] at hp
  refine (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum ?_ hp)
  intro n
  rw [vonMangoldtTerm_eq, norm_mul, norm_mul, twist_norm, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mangoldtWeight_nonneg _ _)]
  exact mul_le_of_le_one_left (mangoldtWeight_nonneg _ _) (ψ.norm_le_one _)

private theorem weight_hasDerivAt (m : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (weight m)
      (((m - 1 : ℕ) * log x ^ (m - 1 - 1) - 2 * log x ^ (m - 1)) /
        ((m.factorial : ℝ) * x ^ 3)) x := by
  unfold weight
  have h := ((hasDerivAt_log hx.ne').pow (m - 1)).div
    ((hasDerivAt_id x).pow 2 |>.const_mul (m.factorial : ℝ))
    (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) (pow_ne_zero _ hx.ne'))
  change HasDerivAt (fun y : ℝ => log y ^ (m - 1) / ((m.factorial : ℝ) * y ^ 2)) _ x at h
  convert h using 1
  simp only [Pi.pow_apply, id_eq, Nat.reduceSub, Nat.cast_ofNat, pow_one, mul_one]
  field_simp

private theorem logMoment (k : ℕ) :
    IntegrableOn (fun x : ℝ => log x ^ k / x ^ 2) (Ioi 1) ∧
      (∫ x in Ioi (1 : ℝ), log x ^ k / x ^ 2) = (k.factorial : ℝ) := by
  let g : ℝ → ℝ := fun u => exp (-u) * u ^ k
  have hg : IntegrableOn g (Ioi 0) ∧ (∫ u in Ioi (0 : ℝ), g u) = (k.factorial : ℝ) := by
    have hpos : 0 < (k : ℝ) + 1 := by positivity
    have he : ∀ u : ℝ, exp (-u) * u ^ ((k : ℝ) + 1 - 1) = g u := by
      simp [g, Real.rpow_natCast]
    exact ⟨by simpa only [he] using GammaIntegral_convergent hpos,
      by simpa only [he, Gamma_nat_eq_factorial] using (Gamma_eq_integral hpos).symm⟩
  have he : EqOn (fun x : ℝ => x⁻¹ • g (log x)) (fun x => log x ^ k / x ^ 2) (Ioi 1) := by
    intro x hx
    have hx' : 0 < x := zero_lt_one.trans hx
    simp only [g, smul_eq_mul, exp_neg, exp_log hx']
    ring
  have hi := (integrableOn_comp_log_Ioi g zero_lt_one).2 (by simpa using hg.1)
  have hv := integral_comp_log_Ioi g zero_lt_one
  rw [log_one, hg.2] at hv
  exact ⟨hi.congr_fun he measurableSet_Ioi,
    (setIntegral_congr_fun measurableSet_Ioi he).symm.trans hv⟩

private theorem derivative_majorized (m : ℕ) {x : ℝ} (hx : 1 < x) :
    x * |deriv (weight m) x| ≤
      ((m - 1 : ℕ) : ℝ) / (m.factorial : ℝ) * (log x ^ (m - 1 - 1) / x ^ 2) +
        2 / (m.factorial : ℝ) * (log x ^ (m - 1) / x ^ 2) := by
  have hx' : 0 < x := zero_lt_one.trans hx
  have hlog := log_nonneg hx.le
  rw [(weight_hasDerivAt m hx').deriv, abs_div, abs_of_pos (by positivity : 0 < (m.factorial : ℝ) * x ^ 3)]
  calc
    _ ≤ x * (((m - 1 : ℕ) : ℝ) * log x ^ (m - 1 - 1) + 2 * log x ^ (m - 1)) /
        ((m.factorial : ℝ) * x ^ 3) := by
      rw [mul_div_assoc]
      gcongr
      simpa only [sub_zero, zero_sub, abs_neg, abs_of_nonneg (show 0 ≤ ((m - 1 : ℕ) : ℝ) * log x ^ (m - 1 - 1) by positivity),
        abs_of_nonneg (show 0 ≤ 2 * log x ^ (m - 1) by positivity)] using
        abs_sub_le (((m - 1 : ℕ) : ℝ) * log x ^ (m - 1 - 1)) (0 : ℝ)
          (2 * log x ^ (m - 1))
    _ = _ := by field_simp

theorem sexticCoefficient_integral_bound : SexticTrivialSpec.integralBoundStatement := by
  intro m hm
  change IntegrableOn (fun x => x * |deriv (weight m) x|) (Ioi 1) ∧
    (∫ x in Ioi (1 : ℝ), x * |deriv (weight m) x|) ≤ 3 / (m : ℝ)
  let a : ℝ := ((m - 1 : ℕ) : ℝ) / m.factorial
  let b : ℝ := 2 / m.factorial
  let f : ℝ → ℝ := fun x => x * |deriv (weight m) x|
  let g : ℝ → ℝ := fun x => a * (log x ^ (m - 1 - 1) / x ^ 2) +
    b * (log x ^ (m - 1) / x ^ 2)
  have hg := ((logMoment (m - 1 - 1)).1.const_mul a).add ((logMoment (m - 1)).1.const_mul b)
  have hle : ∀ x ∈ Ioi (1 : ℝ), f x ≤ g x := fun _ hx => derivative_majorized m hx
  have hf : IntegrableOn f (Ioi 1) := by
    have hfm : Measurable f := by
      simp only [f, ← Real.norm_eq_abs]
      change Measurable ((id : ℝ → ℝ) * fun x => ‖deriv (weight m) x‖)
      exact measurable_id.mul (measurable_deriv (weight m)).norm
    apply hg.mono' hfm.aestronglyMeasurable
    filter_upwards [self_mem_ae_restrict (μ := volume) measurableSet_Ioi] with x hx
    rw [Real.norm_of_nonneg (mul_nonneg (zero_lt_one.trans hx).le (abs_nonneg _))]
    exact hle x hx
  refine ⟨hf, (setIntegral_mono_on hf hg measurableSet_Ioi hle).trans ?_⟩
  change (∫ x in Ioi (1 : ℝ), g x) ≤ _
  rw [show (∫ x in Ioi (1 : ℝ), g x) =
      a * ((m - 1 - 1).factorial : ℝ) + b * ((m - 1).factorial : ℝ) by
    unfold g
    rw [integral_add ((logMoment _).1.const_mul a) ((logMoment _).1.const_mul b),
      integral_const_mul, integral_const_mul, (logMoment _).2, (logMoment _).2]]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  cases k with
  | zero => norm_num [a, b]
  | succ k =>
    simp only [a, b, Nat.succ_sub_one, Nat.factorial_succ, Nat.cast_mul]
    field_simp
    ring_nf
    exact le_rfl


private theorem weight_boundary (m : ℕ) (hm : 1 ≤ m) {x : ℝ} (hx : 1 ≤ x) :
    x * weight m x ≤ 1 / (m : ℝ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have hx' : 0 < x := zero_lt_one.trans_le hx
  have h := Real.pow_div_factorial_le_exp (log x) (log_nonneg hx) k
  rw [exp_log hx'] at h
  have hk : (0 : ℝ) < (k.succ : ℕ) := by positivity
  calc
    x * weight k.succ x = (log x ^ k / (k.factorial : ℝ)) / (x * (k.succ : ℕ)) := by
      simp only [weight, Nat.succ_sub_one, Nat.factorial_succ, Nat.cast_mul]
      field_simp
    _ ≤ x / (x * (k.succ : ℕ)) := div_le_div_of_nonneg_right h (mul_nonneg hx'.le hk.le)
    _ = _ := by field_simp

theorem sexticCoefficient_principal_bound : SexticTrivialSpec.principalBoundStatement := by
  obtain ⟨C, hC, hψ⟩ := PrimeCounts.psiBound
  have hψ' (x : ℝ) (hx : 1 ≤ x) : Chebyshev.psi x ≤ C * x := by
    by_cases h : 2 ≤ x
    · exact hψ x h
    · rw [Chebyshev.psi_eq_zero_of_lt_two (lt_of_not_ge h)]
      positivity
  refine ⟨4 * C, by positivity, ?_⟩
  intro m hm
  rw [principal_re m hm]
  apply Real.tsum_le_of_sum_range_le (mangoldtWeight_nonneg m)
  intro N
  cases N with
  | zero => simp; positivity
  | succ N =>
    by_cases hN : N = 0
    · subst N
      simp [mangoldtWeight]
      positivity
    have hN' : (1 : ℝ) ≤ N := by exact_mod_cast (Nat.pos_of_ne_zero hN : 1 ≤ N)
    have hd : ContinuousOn (deriv (weight m)) (Icc (1 : ℝ) N) := by
      refine ContinuousOn.congr (f := fun x =>
        (((m - 1 : ℕ) : ℝ) * log x ^ (m - 1 - 1) - 2 * log x ^ (m - 1)) /
          ((m.factorial : ℝ) * x ^ 3)) ?_ ?_
      · have hl : ContinuousOn log (Icc (1 : ℝ) N) :=
          fun x hx => (continuousAt_log (zero_lt_one.trans_le hx.1).ne').continuousWithinAt
        exact ((continuousOn_const.mul (hl.pow _)).sub (continuousOn_const.mul (hl.pow _))).div
          (continuousOn_const.mul (continuousOn_id.pow _))
          (fun x hx => mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
            (pow_ne_zero _ (zero_lt_one.trans_le hx.1).ne'))
      · exact fun x hx => (weight_hasDerivAt m (zero_lt_one.trans_le hx.1)).deriv
    have hdi : IntegrableOn (deriv (weight m)) (Icc (1 : ℝ) N) :=
      hd.integrableOn_compact isCompact_Icc
    have hAbel := sum_mul_eq_sub_integral_mul₀' (f := weight m) vonMangoldt (by simp) N
      (fun x hx => (weight_hasDerivAt m (zero_lt_one.trans_le hx.1)).differentiableAt) hdi
    have hpN : (∑ n ∈ Finset.Icc 0 N, vonMangoldt n) = Chebyshev.psi N := by
      rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast]
    rw [hpN] at hAbel
    simp_rw [← Chebyshev.psi_eq_sum_Icc] at hAbel
    -- Rewrite the finite sum as the Abel boundary term plus the signed integral.
    rw [show Finset.range (N + 1) = Finset.Icc 0 N by
      ext n
      simp]
    change (∑ n ∈ Finset.Icc 0 N, weight m n * vonMangoldt n) ≤ _
    rw [hAbel]
    have hb : weight m N * Chebyshev.psi N ≤ C / (m : ℝ) := calc
      _ ≤ weight m N * (C * N) :=
        mul_le_mul_of_nonneg_left (hψ' N hN') (weight_nonneg _ hN')
      _ = C * ((N : ℝ) * weight m N) := by ring
      _ ≤ C * (1 / (m : ℝ)) := mul_le_mul_of_nonneg_left (weight_boundary m hm hN') hC.le
      _ = _ := by ring
    obtain ⟨hi, hiBound⟩ := sexticCoefficient_integral_bound m hm
    change IntegrableOn (fun x => x * |deriv (weight m) x|) (Ioi 1) at hi
    change (∫ x in Ioi (1 : ℝ), x * |deriv (weight m) x|) ≤ 3 / (m : ℝ) at hiBound
    have hSub : Ioc (1 : ℝ) N ⊆ Ioi 1 := fun _ hx => hx.1
    have hInt : IntegrableOn (fun x => deriv (weight m) x * Chebyshev.psi x) (Ioc (1 : ℝ) N) := by
      simp_rw [Chebyshev.psi_eq_sum_Icc]
      exact (integrableOn_mul_sum_Icc vonMangoldt zero_le_one hdi).mono_set Ioc_subset_Icc_self
    have hNeg :
        -(∫ x in Ioc (1 : ℝ) N, deriv (weight m) x * Chebyshev.psi x) ≤ C * (3 / (m : ℝ)) := calc
      _ = ∫ x in Ioc (1 : ℝ) N, -(deriv (weight m) x * Chebyshev.psi x) := by rw [integral_neg]
      _ ≤ ∫ x in Ioc (1 : ℝ) N, C * (x * |deriv (weight m) x|) := by
        refine setIntegral_mono_on hInt.neg ((hi.mono_set hSub).const_mul C) measurableSet_Ioc ?_
        intro x hx
        rw [← neg_mul]
        calc
          _ ≤ |deriv (weight m) x| * Chebyshev.psi x :=
            mul_le_mul_of_nonneg_right (neg_le_abs _) (Chebyshev.psi_nonneg _)
          _ ≤ |deriv (weight m) x| * (C * x) :=
            mul_le_mul_of_nonneg_left (hψ' x hx.1.le) (abs_nonneg _)
          _ = _ := by ring
      _ = C * (∫ x in Ioc (1 : ℝ) N, x * |deriv (weight m) x|) := integral_const_mul _ _
      _ ≤ C * (∫ x in Ioi (1 : ℝ), x * |deriv (weight m) x|) := by
        refine mul_le_mul_of_nonneg_left (setIntegral_mono_set hi ?_ hSub.eventuallyLE) hC.le
        filter_upwards [self_mem_ae_restrict (μ := volume) measurableSet_Ioi] with x hx
        exact mul_nonneg (zero_lt_one.trans hx).le (abs_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left hiBound hC.le
    rw [sub_eq_add_neg]
    exact (add_le_add hb hNeg).trans_eq (by ring)

end OrdinaryV89
