import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.CountingFunctions
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.RepresentationClosure
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.PrimeConvolutions
import Batteries.Tactic.OpenPrivate

open scoped BigOperators

namespace ArithmeticShiftLaws

noncomputable section

open private scalarClass_congr moebius_convolution_constantOne
  from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.RepresentationClosure

abbrev primeIndicator := PrimeConvolutionsSpec.primeIndicator
abbrev squarefreePrimeCountIndicator := PrimeConvolutionsSpec.squarefreePrimeCountIndicator
abbrev omegaBinomial := PrimeConvolutionsSpec.omegaBinomial

private theorem invert_divisor_sum {f g : ℕ → ℂ}
    (h : ∀ n : ℕ, 0 < n → (∑ d ∈ n.divisors, f d) = g n) :
    EqOnPositive (dirichletConvolution moebius g) f := by
  have hz : EqOnPositive g (dirichletConvolution constantOne f) := by
    intro n hn
    rw [constantOne_convolution_apply f n hn, h n hn]
  intro n hn
  exact (dirichletConvolution_congr (fun _ _ => rfl) hz n hn).trans
    (moebius_convolution_constantOne f n hn)

theorem moebius_convolution_omega :
    EqOnPositive (dirichletConvolution moebius (fun n => (omega n : ℂ))) primeIndicator := by
  apply invert_divisor_sum
  intro n hn
  have h := congrArg (fun m : ℕ => (m : ℂ)) (omega_sum_divisors n hn)
  push_cast at h
  simpa only [primeIndicator, PrimeConvolutionsSpec.primeIndicator, apply_ite,
    Nat.cast_one, Nat.cast_zero] using h

theorem moebius_convolution_log :
    EqOnPositive (dirichletConvolution moebius (fun n => (Real.log (n : ℝ) : ℂ)))
      (fun n => (vonMangoldt n : ℂ)) := by
  apply invert_divisor_sum
  intro n hn
  exact_mod_cast vonMangoldt_sum_divisors n hn

private theorem squarefreePrimeCountIndicator_sum_divisors (k n : ℕ) (hn : 0 < n) :
    (∑ d ∈ n.divisors, squarefreePrimeCountIndicator k d) = omegaBinomial k n := by
  classical
  calc
    _ = ∑ d ∈ n.divisors with Squarefree d, (if omega d = k then (1 : ℂ) else 0) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro d _
      by_cases hd : Squarefree d <;> simp [PrimeConvolutionsSpec.squarefreePrimeCountIndicator, hd]
    _ = ∑ s ∈ n.primeFactors.powerset, (if s.card = k then (1 : ℂ) else 0) := by
      rw [Nat.sum_divisors_filter_squarefree hn.ne', Nat.factors_eq, List.toFinset_coe,
        Nat.toFinset_factors]
      apply Finset.sum_congr rfl
      intro s hs
      have hp := Nat.primeFactors_prod fun p hp =>
        Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hs hp)
      have hprod : (∏ p ∈ s, p) = s.val.prod := by
        rw [Finset.prod_eq_multiset_prod, Multiset.map_id']
      change (if s.val.prod.primeFactors.card = k then (1 : ℂ) else 0) = _
      rw [← hprod, hp]
    _ = _ := by
      rw [← Finset.sum_filter]
      have hfilter :
          n.primeFactors.powerset.filter (fun s => s.card = k) = n.primeFactors.powersetCard k := by
        ext s
        simp
      simp [hfilter, Finset.card_powersetCard, PrimeConvolutionsSpec.omegaBinomial,
        CountingFunctionsSpec.omega]

theorem moebius_convolution_omegaBinomial (k : ℕ) :
    EqOnPositive (dirichletConvolution moebius (omegaBinomial k))
      (squarefreePrimeCountIndicator k) :=
  invert_divisor_sum (squarefreePrimeCountIndicator_sum_divisors k)

private theorem scalarClass_omega : InScalarClass (fun n => (omega n : ℂ)) := by
  apply scalarClass_additive
  intro m n hm hn hc
  change (↑(omega (m * n)) : ℂ) = ↑(omega m) + ↑(omega n)
  exact_mod_cast omega_additive m n hm hn hc

private theorem scalarClass_log : InScalarClass (fun n => (Real.log (n : ℝ) : ℂ)) := by
  apply scalarClass_additive
  intro m n hm hn _
  change (↑(Real.log (↑(m * n) : ℝ)) : ℂ) = _
  rw [Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr hm.ne') (Nat.cast_ne_zero.mpr hn.ne'),
    Complex.ofReal_add]

private theorem scalarClass_moebius : InScalarClass moebius :=
  scalarClass_multiplicative moebius_isMultiplicative

private theorem scalarClass_constantOne : InScalarClass (constantOne (R := ℂ)) :=
  scalarClass_multiplicative ⟨rfl, fun _ _ _ _ _ => (one_mul (1 : ℂ)).symm⟩

theorem scalarClass_primeIndicator : InScalarClass primeIndicator :=
  scalarClass_congr (scalarClass_convolution scalarClass_moebius scalarClass_omega)
    moebius_convolution_omega

theorem scalarClass_vonMangoldt : InScalarClass (fun n => (vonMangoldt n : ℂ)) :=
  scalarClass_congr (scalarClass_convolution scalarClass_moebius scalarClass_log)
    moebius_convolution_log

private theorem cast_choose_succ (m k : ℕ) :
    (m.choose (k + 1) : ℂ) = (m.choose k : ℂ) * ((m : ℂ) - (k : ℂ)) / (↑(k + 1) : ℂ) := by
  by_cases h : k ≤ m
  · apply (eq_div_iff (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k))).2
    have he := congrArg (fun n : ℕ => (n : ℂ)) (Nat.choose_succ_right_eq m k)
    simpa only [Nat.cast_mul, Nat.cast_sub h] using he
  · have hk : m < k := Nat.lt_of_not_ge h
    rw [Nat.choose_eq_zero_of_lt hk, Nat.choose_eq_zero_of_lt (hk.trans (Nat.lt_succ_self k))]
    simp

theorem scalarClass_omegaBinomial (k : ℕ) : InScalarClass (omegaBinomial k) := by
  induction k with
  | zero =>
    exact scalarClass_congr scalarClass_constantOne (by
      intro n _
      simp [CoreSpec.constantOne, PrimeConvolutionsSpec.omegaBinomial])
  | succ k ih =>
    have hshift : InScalarClass (fun n => (omega n : ℂ) - (k : ℂ)) := by
      simpa [CoreSpec.constantOne, sub_eq_add_neg] using
        scalarClass_linearCombination 1 (-(k : ℂ)) scalarClass_omega scalarClass_constantOne
    have hprod := scalarClass_pointwiseMul ih hshift
    apply scalarClass_congr
      (scalarClass_linearCombination (↑(k + 1) : ℂ)⁻¹ 0 hprod scalarClass_constantOne)
    intro n _
    simp only [zero_mul, add_zero, mul_comm ((↑(k + 1) : ℂ)⁻¹),
      PrimeConvolutionsSpec.omegaBinomial]
    exact (cast_choose_succ (omega n) k).symm

theorem scalarClass_squarefreePrimeCountIndicator (k : ℕ) :
    InScalarClass (squarefreePrimeCountIndicator k) :=
  scalarClass_congr (scalarClass_convolution scalarClass_moebius (scalarClass_omegaBinomial k))
    (moebius_convolution_omegaBinomial k)

theorem scalarClass_pointMass (d : ℕ) (hd : 0 < d) : InScalarClass (pointMass d) := by
  induction d using Nat.recOnPrimeCoprime with
  | zero => omega
  | prime_pow p e hp =>
    cases e with
    | zero =>
      apply scalarClass_multiplicative
      refine ⟨by simp [CoreSpec.pointMass], ?_⟩
      intro m n hm hn _
      simp only [pow_zero, CoreSpec.pointMass,
        mul_eq_one_iff_of_one_le (Nat.one_le_iff_ne_zero.mpr hm.ne')
          (Nat.one_le_iff_ne_zero.mpr hn.ne')]
      split_ifs <;> simp_all
    | succ e =>
      apply scalarClass_primePowerSupported
      intro n _ hn
      have hne : n ≠ p ^ (e + 1) := by
        rintro rfl
        exact hn ((isPrimePow_pow_iff (Nat.succ_ne_zero e)).mpr hp.isPrimePow)
      simp [CoreSpec.pointMass, hne]
  | coprime a b ha hb _ iha ihb =>
    have ha' : 0 < a := Nat.one_pos.trans ha
    have hb' : 0 < b := Nat.one_pos.trans hb
    exact scalarClass_congr (scalarClass_convolution (iha ha') (ihb hb'))
      (pointMass_convolution a b ha' hb')

end

end ArithmeticShiftLaws
