import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.StripDeriv
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZPeriodic
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Euler
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ResultZ
open Complex Finset Filter MeasureTheory Metric Set
open scoped Classical Topology

namespace LocalUniformity.StripDeriv

open StripDerivSpec
noncomputable section

noncomputable def removedFactors_conditional : removedFactorsType := @removedFactors
noncomputable def poleRemoved_conditional : poleRemovedType := @poleRemoved
noncomputable def regularizedDerivative_conditional : regularizedDerivativeType :=
  @regularizedDerivative

theorem inducedFactors_conditional : inducedFactorsStatement := by
  intro m q _ _ h ψ s hs
  exact DirichletCharacter.LFunction_changeLevel h ψ hs

theorem factorBounds_conditional : factorBoundsStatement := by
  intro m q _ _ ψ s hs
  have small (p : ℕ) (hp : p ∈ q.primeFactors) : ‖ψ p * (p : ℂ) ^ (-s)‖ < 1 := by
    have hp' : 1 < (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
    rw [norm_mul, ← ofReal_natCast, norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans hp'), neg_re]
    calc
      _ ≤ 1 * (p : ℝ) ^ (-s.re) :=
        mul_le_mul_of_nonneg_right (ψ.norm_le_one _) (by positivity)
      _ < 1 := by
        rw [one_mul, Real.rpow_lt_one_iff_of_pos (zero_lt_one.trans hp')]
        exact .inl ⟨hp', neg_lt_zero.mpr hs⟩
  refine ⟨Finset.prod_ne_zero_iff.mpr fun p hp ↦ ?_, ?_, ?_⟩
  · apply sub_ne_zero.mpr
    intro he
    simpa [← he] using small p hp
  · unfold removedFactors
    calc
      _ ≤ ∏ p ∈ q.primeFactors, ‖1 - ψ p * (p : ℂ) ^ (-s)‖ := Finset.norm_prod_le _ _
      _ ≤ ∏ _p ∈ q.primeFactors, (2 : ℝ) := by
        apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
        intro p hp
        exact (norm_sub_le _ _).trans (by rw [norm_one]; linarith [small p hp])
      _ = _ := Finset.prod_const _
  · calc
      _ = ∏ _p ∈ q.primeFactors, (2 : ℕ) := (Finset.prod_const _).symm
      _ ≤ ∏ p ∈ q.primeFactors, p :=
        Finset.prod_le_prod fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
      _ ≤ q := Nat.le_of_dvd (NeZero.pos q) (Nat.prod_primeFactors_dvd q)

private theorem L_ne_zero (hZ : ResultZSpec.nonvanishingOfWidthStatement)
    {Δ : ℝ} (hΔ : 0 < Δ) (hΔ' : Δ ≤ WidthSpec.delta)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ}
    (hs : 1 - Δ < s.re) (hreg : χ ≠ 1 ∨ s ≠ 1) : χ.LFunction s ≠ 0 := by
  let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hs0 : 0 < s.re := by unfold WidthSpec.delta at hΔ'; linarith
  have hprim : χ.primitiveCharacter ≠ 1 ∨ s ≠ 1 := by
    refine hreg.imp_left fun hχ hψ => hχ ?_
    rw [← χ.changeLevel_primitiveCharacter, hψ, DirichletCharacter.changeLevel_one]
  have heq := inducedFactors_conditional χ.conductor q χ.conductor_dvd_level
    χ.primitiveCharacter s hprim
  rw [χ.changeLevel_primitiveCharacter] at heq
  rw [heq]
  exact mul_ne_zero
    (hZ Δ hΔ hΔ' _ _ χ.primitiveCharacter_isPrimitive s hs hprim)
    (factorBounds_conditional χ.conductor q χ.primitiveCharacter s hs0).1

theorem nonvanishing_conditional (hZ : ResultZSpec.nonvanishingOfWidthStatement) :
    nonvanishingStatement := by
  intro Δ hΔ hΔ' q _ χ s hs
  have hL := L_ne_zero hZ hΔ hΔ' χ hs
  refine ⟨?_, hL⟩
  by_cases hχ : χ = 1
  · subst χ
    simp only [poleRemoved, ite_true]
    by_cases hs1 : s = 1
    · exact hs1 ▸ DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero q
    · rw [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs1]
      exact mul_ne_zero (sub_ne_zero.mpr hs1) (hL (.inr hs1))
  · simpa [poleRemoved, hχ] using hL (.inl hχ)

open private character_periodic sum_initialSegment from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZPeriodic

private theorem period_split (a : ℕ → ℂ) {q : ℕ} (ha : ZPeriodic.PositivePeriodic a q)
    (n : ℕ) :
    (∑ j ∈ initialSegment (n + q), a j) =
      (∑ j ∈ initialSegment q, a j) + (∑ j ∈ initialSegment n, a j) := by
  simp only [sum_initialSegment]
  rw [Nat.add_comm n q, sum_range_add]
  congr 1
  exact sum_congr rfl fun j _ => by
    rw [show q + j + 1 = j + 1 + q by omega, ha (j + 1) (Nat.succ_pos j)]

private theorem norm_initial_sum {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (k : ℕ) : ‖∑ n ∈ initialSegment k, characterSequence χ n‖ ≤ (k : ℝ) := by
  calc
    _ ≤ ∑ n ∈ initialSegment k, ‖characterSequence χ n‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ initialSegment k, (1 : ℝ) := sum_le_sum fun n _ => χ.norm_le_one n
    _ = _ := by simp [initialSegment, Nat.card_Icc]

private theorem norm_mean {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    ‖ZPeriodic.periodMean (characterSequence χ) q‖ ≤ 1 := by
  rw [ZPeriodic.periodMean, norm_div, Complex.norm_natCast,
    div_le_one (by exact_mod_cast NeZero.pos q)]
  exact norm_initial_sum χ q

private theorem norm_remainder {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {u : ℝ} (hu : 1 ≤ u) : ‖ZPeriodic.remainder (characterSequence χ) q u‖ ≤ 2 * q := by
  let a := characterSequence χ
  let m := ZPeriodic.periodMean a q
  let D (n : ℕ) := (∑ j ∈ initialSegment n, a j) - m * (n : ℂ)
  have hmean : m * (q : ℂ) = ∑ j ∈ initialSegment q, a j :=
    div_mul_cancel₀ _ (by exact_mod_cast NeZero.ne q)
  have hperiod : Function.Periodic D q := by
    intro n
    simp only [D, period_split a (character_periodic χ) n, Nat.cast_add, mul_add, hmean]
    ring
  have hfloor := Nat.floor_le (show 0 ≤ u by linarith)
  have hfrac : ‖(((⌊u⌋₊ : ℝ) - u : ℝ) : ℂ)‖ ≤ 1 := by
    rw [norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [Nat.lt_floor_add_one u]
  have hd : ZPeriodic.remainder a q u =
      D ⌊u⌋₊ + m * (((⌊u⌋₊ : ℝ) - u : ℝ) : ℂ) := by
    simp only [ZPeriodic.remainder, ZPeriodic.partialSum, D, ofReal_sub, ofReal_natCast, m]
    ring
  let k := ⌊u⌋₊ % q
  have hk : (k : ℝ) + 1 ≤ q := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.mod_lt ⌊u⌋₊ (NeZero.pos q))
  have hm : ‖m‖ ≤ 1 := norm_mean χ
  rw [hd, ← hperiod.map_mod_nat ⌊u⌋₊]
  change ‖D k + m * _‖ ≤ _
  calc
    _ ≤ ‖D k‖ + ‖m * (((⌊u⌋₊ : ℝ) - u : ℝ) : ℂ)‖ := norm_add_le _ _
    _ ≤ ((k : ℝ) + k) + 1 := by
      apply add_le_add
      · unfold D
        refine (norm_sub_le _ _).trans (add_le_add (norm_initial_sum χ k) ?_)
        rw [norm_mul, Complex.norm_natCast]
        exact mul_le_of_le_one_left (by positivity) hm
      · rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) hm).trans hfrac
    _ ≤ _ := by linarith

private theorem norm_integral {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 0 < s.re) :
    ‖ZPeriodic.integralRemainder (characterSequence χ) q s‖ ≤ 2 * q / s.re := by
  let g := fun u : ℝ => (2 * (q : ℝ)) * u ^ (-s.re - 1)
  have hg : IntegrableOn g (Ioi (1 : ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : -s.re - 1 < -1) zero_lt_one).const_mul _
  have he := norm_integral_le_of_norm_le (f := ZPeriodic.kernel (characterSequence χ) q s)
    (μ := volume.restrict (Ioi (1 : ℝ))) hg
    ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun u (hu : u ∈ Ioi (1 : ℝ)) => by
      rw [ZPeriodic.kernel, norm_mul, norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans hu)]
      simp only [neg_re, add_re, one_re, neg_add]
      change ‖_‖ * u ^ (-s.re + -1) ≤ (2 * (q : ℝ)) * u ^ (-s.re + -1)
      exact mul_le_mul_of_nonneg_right (norm_remainder χ hu.le)
        (Real.rpow_nonneg (zero_lt_one.trans hu).le _)))
  unfold ZPeriodic.integralRemainder
  refine he.trans_eq ?_
  dsimp [g]
  rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) zero_lt_one,
    Real.one_rpow]
  field_simp [hs.ne']
  ring

theorem nonprincipal_conditional : nonprincipalStatement := by
  refine ⟨2, by norm_num, fun q _ χ hχ s hs => ?_⟩
  have hz := ZPeriodic.characterContinuation χ s hs (.inr hχ)
  have hm := ZPeriodic.nonprincipalMean χ hχ
  have heq : χ.LFunction s = s * ZPeriodic.integralRemainder (characterSequence χ) q s := by
    simpa [ZPeriodic.continuation, hm] using hz
  refine ⟨?_, ?_⟩
  · simpa [ZPeriodic.integralRemainder, ZPeriodic.kernel, ZPeriodic.remainder, hm] using heq
  · rw [heq, norm_mul]
    calc
      _ ≤ ‖s‖ * (2 * q / s.re) :=
        mul_le_mul_of_nonneg_left (norm_integral χ hs) (norm_nonneg _)
      _ = _ := by ring

theorem principal_conditional : principalStatement := by
  have hχ (n : ℕ) : characterSequence (1 : DirichletCharacter ℂ 1) n = 1 := by
    exact MulChar.one_apply (isUnit_of_subsingleton _)
  refine ⟨fun s hs hs1 => ?_, fun q _ s hs => ?_, fun q _ => ?_⟩
  · have heq := ZPeriodic.characterContinuation (1 : DirichletCharacter ℂ 1) s hs (.inl hs1)
    rw [DirichletCharacter.LFunction_modOne_eq] at heq
    have hm : ZPeriodic.periodMean (characterSequence (1 : DirichletCharacter ℂ 1)) 1 = 1 := by
      simp [ZPeriodic.periodMean, hχ, initialSegment]
    have ha (u : ℝ) :
        ZPeriodic.partialSum (characterSequence (1 : DirichletCharacter ℂ 1)) u =
          (⌊u⌋₊ : ℂ) := by
      simp [ZPeriodic.partialSum, hχ, initialSegment, Nat.card_Icc]
    rw [heq]
    simp only [ZPeriodic.continuation, ZPeriodic.integralRemainder, ZPeriodic.kernel,
      ZPeriodic.remainder, hm, ha, one_mul, ofReal_natCast]
    simp_rw [← neg_sub (↑⌊_⌋₊ : ℂ), neg_mul, integral_neg, mul_neg, sub_eq_add_neg, neg_neg]
  · change DirichletCharacter.LFunctionTrivChar q s = _
    rw [DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta (N := q) hs]
    simp only [removedFactors]
    congr 1
    apply Finset.prod_congr rfl
    intro p _
    rw [MulChar.one_apply (isUnit_of_subsingleton (_ : ZMod 1)), one_mul]
  · simp only [poleRemoved, ite_true]
    exact ⟨DirichletCharacter.differentiable_LFunctionTrivChar₁ q,
      DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero q,
      fun _ hs => Function.update_of_ne hs _ _⟩

private theorem differentiable_poleRemoved {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    Differentiable ℂ (poleRemoved χ) := by
  by_cases hχ : χ = 1
  · simpa [poleRemoved, hχ] using DirichletCharacter.differentiable_LFunctionTrivChar₁ q
  · simpa [poleRemoved, hχ] using DirichletCharacter.differentiable_LFunction hχ

private theorem norm_poleRemoved {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 / 2 < s.re) :
    ‖poleRemoved χ s‖ ≤ 8 * (q : ℝ) * (1 + ‖s‖) ^ 2 := by
  have hs0 : 0 < s.re := by linarith
  have hq : 1 ≤ (q : ℝ) := by exact_mod_cast NeZero.pos q
  have hn := norm_nonneg s
  have hi : ‖ZPeriodic.integralRemainder (characterSequence χ) q s‖ ≤ 4 * (q : ℝ) := by
    apply (norm_integral χ hs0).trans
    rw [div_le_iff₀ hs0]
    nlinarith
  by_cases hχ : χ = 1
  · by_cases hs1 : s = 1
    · subst χ
      subst s
      have hp := (factorBounds_conditional 1 q (1 : DirichletCharacter ℂ 1) 1
        (by simp)).2
      have heq : poleRemoved (1 : DirichletCharacter ℂ q) 1 =
          removedFactors (1 : DirichletCharacter ℂ 1) q 1 := by
        simp only [poleRemoved, ite_true, DirichletCharacter.LFunctionTrivChar₁,
          Function.update_self, removedFactors, cpow_neg_one]
        apply Finset.prod_congr rfl
        intro p _
        rw [MulChar.one_apply (isUnit_of_subsingleton (_ : ZMod 1)), one_mul]
      have hb : (2 : ℝ) ^ q.primeFactors.card ≤ (q : ℝ) := by exact_mod_cast hp.2
      rw [heq]
      exact (hp.1.trans hb).trans (by simp; linarith)
    · have heq : poleRemoved χ s =
          ZPeriodic.periodMean (characterSequence χ) q * s +
            (s - 1) * (s * ZPeriodic.integralRemainder (characterSequence χ) q s) := by
        have hc := ZPeriodic.characterContinuation χ s hs0 (.inl hs1)
        have hmul : poleRemoved χ s = (s - 1) * χ.LFunction s := by
          subst χ
          simpa only [poleRemoved, ite_true] using
            (show DirichletCharacter.LFunctionTrivChar₁ q s = _ from Function.update_of_ne hs1 _ _)
        rw [hmul, hc, ZPeriodic.continuation]
        field_simp [sub_ne_zero.mpr hs1]
      rw [heq]
      calc
        _ ≤ ‖ZPeriodic.periodMean (characterSequence χ) q‖ * ‖s‖ +
              ‖s - 1‖ * (‖s‖ * ‖ZPeriodic.integralRemainder (characterSequence χ) q s‖) := by
            simpa only [norm_mul] using norm_add_le
              (ZPeriodic.periodMean (characterSequence χ) q * s)
              ((s - 1) * (s * ZPeriodic.integralRemainder (characterSequence χ) q s))
        _ ≤ ‖s‖ + (‖s‖ + 1) * (‖s‖ * (4 * q)) :=
          add_le_add (mul_le_of_le_one_left hn (norm_mean χ))
            (mul_le_mul (by simpa using norm_sub_le s 1)
              (mul_le_mul_of_nonneg_left hi hn) (by positivity) (by positivity))
        _ ≤ _ := by nlinarith [mul_nonneg (sub_nonneg.mpr hq) hn,
            mul_nonneg (by positivity : 0 ≤ (q : ℝ)) (sq_nonneg ‖s‖)]
  · have hc := ZPeriodic.characterContinuation χ s hs0 (.inr hχ)
    rw [show poleRemoved χ = χ.LFunction by simp [poleRemoved, hχ], hc, ZPeriodic.continuation, ZPeriodic.nonprincipalMean χ hχ]
    simp only [zero_mul, zero_div, zero_add, norm_mul]
    refine (mul_le_mul_of_nonneg_left hi hn).trans ?_
    nlinarith [mul_nonneg (by positivity : 0 ≤ (q : ℝ)) (sq_nonneg ‖s‖)]

private theorem strip_formula (hZ : ResultZSpec.nonvanishingOfWidthStatement)
    {Δ : ℝ} (hΔ : 0 < Δ) (hΔ' : Δ ≤ WidthSpec.delta) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 - Δ < s.re)
    (hreg : χ ≠ 1 ∨ s ≠ 1) :
    regularizedDerivative χ s = -deriv χ.LFunction s / χ.LFunction s -
      (if χ = 1 then (1 : ℂ) else 0) / (s - 1) := by
  have hL := L_ne_zero hZ hΔ hΔ' χ hs hreg
  by_cases hχ : χ = 1
  · subst χ
    have hs1 := hreg.resolve_left (by simp)
    unfold regularizedDerivative
    simp only [poleRemoved, ite_true]
    rw [DirichletCharacter.deriv_LFunctionTrivChar₁_apply_of_ne_one q hs1,
      DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs1]
    field_simp [sub_ne_zero.mpr hs1, hL]
    ring
  · simp [regularizedDerivative, poleRemoved, hχ]

private theorem norm_at_center :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (s : ℂ), s.re = 2 → Real.exp (-K) ≤ ‖poleRemoved χ s‖ := by
  open EulerSpec in
  let f : ArithmeticSequence := fun _ => 1
  let K : ℝ := ∑' i, ‖EulerSpec.logTerm f i 2‖
  refine ⟨K, tsum_nonneg (fun _ => norm_nonneg _), fun q _ χ s hs => ?_⟩
  have hf := (Euler.euler_logarithm f (by intro n hn; simp [f])
    (by intro m n hm hn; simp [f]) rfl).2.2
  let a := characterSequence χ
  have ha := (Euler.euler_logarithm a (fun n _ => χ.norm_le_one n)
    (by intro m n hm hn; simp [a, characterSequence, Nat.cast_mul]) (by simp [a, characterSequence])).2.2
  have hs' : s ∈ EulerSpec.rightHalfPlane := by change 1 < s.re; rw [hs]; norm_num
  obtain ⟨hsum, hexp⟩ := ha s hs'
  have hsumf := (hf 2 (by norm_num [EulerSpec.rightHalfPlane])).1
  have hle (i : Nat.Primes × ℕ) :
      ‖EulerSpec.logTerm a i s‖ ≤ ‖EulerSpec.logTerm f i 2‖ := by
    simp only [EulerSpec.logTerm, EulerSpec.primeTerm, norm_div, norm_pow, norm_mul,
      norm_natCast_cpow_of_pos i.1.prop.pos, neg_re, hs,
      show (2 : ℂ).re = 2 by norm_num, f, one_mul]
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by positivity)
        (mul_le_of_le_one_left (by positivity) (χ.norm_le_one _)) _) (norm_nonneg _)
  have hlog : ‖EulerSpec.eulerLogarithm a s‖ ≤ K :=
    (norm_tsum_le_tsum_norm hsum).trans (hsum.tsum_le_tsum hle hsumf)
  have hLs : Real.exp (-K) ≤ ‖χ.LFunction s‖ := by
    rw [Euler.character_agreement q χ s hs', ← hexp, Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have hn := neg_le_abs (EulerSpec.eulerLogarithm a s).re
    have hb := abs_re_le_norm (EulerSpec.eulerLogarithm a s)
    linarith
  by_cases hχ : χ = 1
  · subst χ
    have hs1 : s ≠ 1 := by rintro rfl; norm_num at hs
    have hn : 1 ≤ ‖s - 1‖ := by
      have h := abs_re_le_norm (s - 1)
      norm_num [sub_re, hs] at h
      exact h
    simp only [poleRemoved, ite_true, DirichletCharacter.LFunctionTrivChar₁,
      Function.update_of_ne hs1, norm_mul]
    exact hLs.trans (le_mul_of_one_le_left (norm_nonneg _) hn)
  · simpa [poleRemoved, hχ] using hLs

/-- Borel–Carathéodory followed by the derivative bound on an interior disk. -/
private theorem disk_log_derivative {F : ℂ → ℂ} {c z : ℂ} {r r₁ R M : ℝ}
    (hr : 0 ≤ r) (hr₁ : r < r₁) (hR : r₁ < R) (hM : 0 < M)
    (hF : DifferentiableOn ℂ F (ball c R))
    (hnz : ∀ w ∈ ball c R, F w ≠ 0)
    (hlog : ∀ w ∈ ball c R, Real.log ‖F w‖ - Real.log ‖F c‖ ≤ M)
    (hz : dist z c ≤ r) :
    ‖deriv F z / F z‖ ≤ (4 * r₁ / (R - r₁) / (r₁ - r)) * M := by
  have hR0 : 0 < R := by linarith
  have hr₁0 : 0 < r₁ := hr.trans_lt hr₁
  have : ContractibleSpace (ball c R) := contractibleSpace_ball hR0
  obtain ⟨g, hg, hexp⟩ := Complex.exists_continuousOn_eqOn_exp_comp
    (U := ball c R) (show SimplyConnectedSpace (ball c R) from inferInstance)
    isOpen_ball hF.continuousOn (by rintro ⟨w, hw, he⟩; exact hnz w hw he)
  have hd (w : ℂ) (hw : w ∈ ball c R) : HasDerivAt g (deriv F w / F w) w := by
    have he : exp (g w) = F w := hexp hw
    have hex := Complex.hasStrictDerivAt_exp (g w)
    have hne := Complex.exp_ne_zero (x := g w)
    have hc := (hg w hw).continuousAt (isOpen_ball.mem_nhds hw)
    have hleft := hc.eventually (hex.eventually_left_inverse hne)
    have hEq : (fun x => hex.localInverse exp (exp (g w)) (g w) hne (F x)) =ᶠ[𝓝 w] g := by
      filter_upwards [hleft, isOpen_ball.mem_nhds hw] with x hx hxB
      rw [← show exp (g x) = F x from hexp hxB]
      exact hx
    have hdF := ((hF w hw).differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
    let invExp := hex.localInverse exp (exp (g w)) (g w) hne
    have hinv : HasStrictDerivAt invExp (F w)⁻¹ (F w) := by
      rw [← he]
      exact hex.to_localInverse hne
    simpa only [div_eq_mul_inv, mul_comm] using
      (hinv.hasDerivAt.comp w hdF).congr_of_eventuallyEq hEq.symm
  let u := fun w : ℂ => g (w + c) - g c
  have hc0 : c ∈ ball c R := mem_ball_self hR0
  have hu (w : ℂ) (hw : w ∈ ball 0 R) : HasDerivAt u (deriv F (w + c) / F (w + c)) w := by
    have hw' : w + c ∈ ball c R := by
      simpa [mem_ball, dist_eq_norm] using hw
    exact ((hd (w + c) hw').comp_add_const w c).sub_const _
  have huDiff : DifferentiableOn ℂ u (ball 0 R) := fun w hw =>
    (hu w hw).differentiableAt.differentiableWithinAt
  have huRe : MapsTo u (ball 0 R) {w | w.re ≤ M} := by
    intro w hw
    have hw' : w + c ∈ ball c R := by
      simpa [mem_ball, dist_eq_norm] using hw
    have hRe (x : ℂ) (hx : x ∈ ball c R) : (g x).re = Real.log ‖F x‖ := by
      rw [← show exp (g x) = F x from hexp hx, Complex.norm_exp, Real.log_exp]
    change (g (w + c)).re - (g c).re ≤ M
    rw [hRe _ hw', hRe _ hc0]
    exact hlog _ hw'
  let B := 2 * M * r₁ / (R - r₁)
  have hsmall (w : ℂ) (hw : ‖w‖ < r₁) : ‖u w‖ ≤ B := by
    have hwR : w ∈ ball 0 R := by simpa using hw.trans hR
    refine (borelCaratheodory_zero hM huDiff huRe hR0 hwR (by simp [u])).trans ?_
    have hden : 0 < R - r₁ := sub_pos.mpr hR
    have hden' : 0 < R - ‖w‖ := sub_pos.mpr (hw.trans hR)
    refine div_le_div₀ (by positivity) ?_ hden ?_
    · gcongr
    · linarith
  let a := z - c
  have ha : ‖a‖ ≤ r := by simpa [a, dist_eq_norm] using hz
  have ha0 : a ∈ ball 0 R := by simpa using ha.trans_lt (hr₁.trans hR)
  have hsub (w : ℂ) (hw : w ∈ ball a (r₁ - r)) : ‖w‖ < r₁ := by
    have hw' : ‖w - a‖ < r₁ - r := by simpa [mem_ball, dist_eq_norm] using hw
    have ht : ‖w‖ ≤ ‖w - a‖ + ‖a‖ := norm_le_norm_sub_add _ _
    linarith
  have hDu : DifferentiableOn ℂ u (ball a (r₁ - r)) :=
    huDiff.mono fun w hw => by simpa using (hsub w hw).trans hR
  have hU : MapsTo u (ball a (r₁ - r)) (closedBall (u a) (2 * B)) := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm]
    rw [two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hsmall w (hsub w hw)) (hsmall a (ha.trans_lt hr₁)))
  have hbound := norm_deriv_le_div_of_mapsTo_ball hDu hU (sub_pos.mpr hr₁)
  have hder := (hu a ha0).deriv
  rw [show a + c = z by simp [a]] at hder
  rw [hder] at hbound
  refine hbound.trans_eq ?_
  dsimp [B]
  ring

private theorem strip_point_bound (hZ : ResultZSpec.nonvanishingOfWidthStatement)
    {Δ : ℝ} (hΔ : 0 < Δ) (hΔ' : Δ ≤ WidthSpec.delta) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (s : ℂ), 1 - WidthSpec.rho0 Δ ≤ s.re → s.re ≤ 2 →
        ‖regularizedDerivative χ s‖ ≤ C * Real.log (2 * q * (3 + |s.im|)) := by
  obtain ⟨K, hK, hcentre⟩ := norm_at_center
  let ρ := WidthSpec.rho0 Δ
  have hρ : 0 < ρ := lt_min (by linarith) (by norm_num)
  have hρΔ : ρ ≤ Δ / 2 := min_le_left _ _
  have hρ₀ : ρ ≤ 1 / 16 := min_le_right _ _
  have hδ : Δ ≤ 1 / 48 := hΔ'
  let r := 1 + ρ
  let r₁ := 1 + 5 * ρ / 4
  let R := 1 + 3 * ρ / 2
  let A := 3 + (Real.log 32 + K + 1) / Real.log 6
  let D := 4 * r₁ / (R - r₁) / (r₁ - r)
  have hlog6 : 0 < Real.log 6 := Real.log_pos (by norm_num)
  have hlog32 : 0 ≤ Real.log 32 := Real.log_nonneg (by norm_num)
  have hA : 0 < A := by dsimp [A]; positivity
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hr₁ : r < r₁ := by dsimp [r, r₁]; linarith
  have hR : r₁ < R := by dsimp [r₁, R]; linarith
  have hD : 0 < D :=
    div_pos (div_pos (mul_pos (by norm_num) (hr.trans_lt hr₁)) (sub_pos.mpr hR)) (sub_pos.mpr hr₁)
  refine ⟨D * A, mul_pos hD hA, fun q _ χ s hlo hhi => ?_⟩
  let c : ℂ := 2 + (s.im : ℂ) * I
  let X : ℝ := 2 * q * (3 + |s.im|)
  have hc : c.re = 2 := by simp [c, mul_re]
  have hcim : c.im = s.im := by simp [c, mul_im]
  have hq : 1 ≤ (q : ℝ) := by exact_mod_cast NeZero.pos q
  have hX : 6 ≤ X := by
    dsimp [X]
    nlinarith [abs_nonneg s.im, mul_nonneg (sub_nonneg.mpr hq) (abs_nonneg s.im)]
  have hX0 : 0 < X := by linarith
  have hlogX : Real.log 6 ≤ Real.log X := Real.log_le_log (by norm_num) hX
  have hM : 0 < A * Real.log X := mul_pos hA (hlog6.trans_le hlogX)
  have hdist : dist s c ≤ r := by
    have heq : s - c = ((s.re - 2 : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [sub_re, sub_im, hc, hcim]
    rw [dist_eq_norm, heq, norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    dsimp [r]
    linarith
  have hnormc : ‖c‖ ≤ 2 + |s.im| := by
    dsimp [c]
    simpa [norm_mul, norm_real, Real.norm_eq_abs] using norm_add_le (2 : ℂ) ((s.im : ℂ) * I)
  have hF_diff : DifferentiableOn ℂ (poleRemoved χ) (ball c R) :=
    (differentiable_poleRemoved χ).differentiableOn
  have hball (w : ℂ) (hw : w ∈ ball c R) : 1 - Δ < w.re := by
    have hd : ‖w - c‖ < R := by simpa [mem_ball, dist_eq_norm] using hw
    have h := abs_re_le_norm (w - c)
    rw [sub_re, hc] at h
    dsimp [R] at hd
    linarith [neg_le_abs (w.re - 2)]
  have hnz (w : ℂ) (hw : w ∈ ball c R) : poleRemoved χ w ≠ 0 :=
    (nonvanishing_conditional hZ Δ hΔ hΔ' q χ w (hball w hw)).1
  have hF_log (w : ℂ) (hw : w ∈ ball c R) :
      Real.log ‖poleRemoved χ w‖ - Real.log ‖poleRemoved χ c‖ ≤ A * Real.log X := by
    have hwre : 1 / 2 < w.re := by linarith [hball w hw]
    have hd : ‖w - c‖ < R := by simpa [mem_ball, dist_eq_norm] using hw
    have hnw : 1 + ‖w‖ ≤ 2 * (3 + |s.im|) := by
      have h := norm_le_norm_sub_add w c
      dsimp [R] at hd
      linarith [abs_nonneg s.im]
    have hFw : ‖poleRemoved χ w‖ ≤ 32 * X ^ 2 := by
      calc
        _ ≤ 8 * (q : ℝ) * (1 + ‖w‖) ^ 2 := norm_poleRemoved χ hwre
        _ ≤ 8 * (q : ℝ) * (2 * (3 + |s.im|)) ^ 2 := by gcongr
        _ ≤ 32 * X ^ 2 := by
          have h := mul_le_mul_of_nonneg_right hq (sq_nonneg (3 + |s.im|))
          dsimp [X]
          nlinarith [mul_nonneg (sub_nonneg.mpr hq) (mul_nonneg (by positivity : 0 ≤ (q : ℝ))
            (sq_nonneg (3 + |s.im|)))]
    have htop := Real.log_le_log (norm_pos_iff.mpr (hnz w hw)) hFw
    rw [Real.log_mul (by norm_num) (pow_ne_zero _ hX0.ne'), Real.log_pow] at htop
    have hbottom := Real.log_le_log (Real.exp_pos _) (hcentre q χ c hc)
    rw [Real.log_exp] at hbottom
    have hconst : Real.log 32 + K + 1 ≤ (Real.log 32 + K + 1) / Real.log 6 * Real.log X := by
      calc
        _ = (Real.log 32 + K + 1) / Real.log 6 * Real.log 6 := by
          field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hlogX (by positivity)
    dsimp [A]
    rw [add_mul]
    push_cast at htop
    linarith [show 0 ≤ Real.log X from hlog6.le.trans hlogX]
  have hbound := disk_log_derivative hr hr₁ hR hM hF_diff hnz hF_log hdist
  unfold regularizedDerivative
  rw [neg_div, norm_neg]
  exact hbound.trans_eq (by dsimp [D, X]; ring)

theorem stripBound_conditional (hZ : ResultZSpec.nonvanishingOfWidthStatement) :
    stripBoundStatement := by
  intro Δ hΔ hΔ'
  obtain ⟨C, hC, hbound⟩ := strip_point_bound hZ hΔ hΔ'
  refine ⟨C, hC, fun q _ χ => ⟨?_, ?_, hbound q χ⟩⟩
  · intro s hs
    have hdiff := differentiable_poleRemoved χ
    have hd : DifferentiableAt ℂ (deriv (poleRemoved χ)) s :=
      (hdiff.differentiableOn.deriv isOpen_univ s (mem_univ s)).differentiableAt
        (Filter.univ_mem)
    exact hd.neg.div (hdiff s) (nonvanishing_conditional hZ Δ hΔ hΔ' q χ s hs).1
  · exact fun _ hs hreg => strip_formula hZ hΔ hΔ' χ hs hreg

end
end LocalUniformity.StripDeriv

theorem _root_.«LocalUniformity».«StripDeriv».«factorBounds» : _root_.«LocalUniformity».«StripDerivSpec».«factorBoundsStatement» :=
  @_root_.«LocalUniformity».«StripDeriv».«factorBounds_conditional»
theorem _root_.«LocalUniformity».«StripDeriv».«inducedFactors» : _root_.«LocalUniformity».«StripDerivSpec».«inducedFactorsStatement» :=
  @_root_.«LocalUniformity».«StripDeriv».«inducedFactors_conditional»
theorem _root_.«LocalUniformity».«StripDeriv».«nonprincipal» : _root_.«LocalUniformity».«StripDerivSpec».«nonprincipalStatement» :=
  @_root_.«LocalUniformity».«StripDeriv».«nonprincipal_conditional»
theorem _root_.«LocalUniformity».«StripDeriv».«nonvanishing» : _root_.«LocalUniformity».«StripDerivSpec».«nonvanishingStatement» :=
  @_root_.«LocalUniformity».«StripDeriv».«nonvanishing_conditional» (@_root_.«LocalUniformity».«ResultZ».«nonvanishing_of_width»)
noncomputable def _root_.«LocalUniformity».«StripDeriv».«poleRemoved» : _root_.«LocalUniformity».«StripDerivSpec».«poleRemovedType» :=
  @_root_.«LocalUniformity».«StripDeriv».«poleRemoved_conditional»
theorem _root_.«LocalUniformity».«StripDeriv».«principal» : _root_.«LocalUniformity».«StripDerivSpec».«principalStatement» :=
  @_root_.«LocalUniformity».«StripDeriv».«principal_conditional»
noncomputable def _root_.«LocalUniformity».«StripDeriv».«regularizedDerivative» : _root_.«LocalUniformity».«StripDerivSpec».«regularizedDerivativeType» :=
  @_root_.«LocalUniformity».«StripDeriv».«regularizedDerivative_conditional»
noncomputable def _root_.«LocalUniformity».«StripDeriv».«removedFactors» : _root_.«LocalUniformity».«StripDerivSpec».«removedFactorsType» :=
  @_root_.«LocalUniformity».«StripDeriv».«removedFactors_conditional»
theorem _root_.«LocalUniformity».«StripDeriv».«stripBound» : _root_.«LocalUniformity».«StripDerivSpec».«stripBoundStatement» :=
  @_root_.«LocalUniformity».«StripDeriv».«stripBound_conditional» (@_root_.«LocalUniformity».«ResultZ».«nonvanishing_of_width»)
