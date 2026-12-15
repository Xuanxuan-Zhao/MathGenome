import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticPositiveForm
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticMoment
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticTrivial
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApConductor
import Batteries.Tactic.OpenPrivate

namespace OrdinaryV89.SexticPositiveForm

open DirichletCharacter LocalUniformity
open private twist_norm from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticAbsolute
open scoped BigOperators

noncomputable section

local notation "PrimePower" => Nat.Primes × ℕ+

private def twistValue {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ)
    (pa : PrimePower) : ℂ :=
  characterSequence χ ((pa.1 : ℕ) ^ (pa.2 : ℕ)) *
    archimedeanTwist ((pa.2 : ℕ) * t) (pa.1 : ℕ)

private theorem weight_nonneg (m : ℕ) (pa : PrimePower) : 0 ≤ primePowerWeight m pa := by
  have hp : (1 : ℝ) ≤ ((pa.1 : ℕ) : ℝ) := by exact_mod_cast pa.1.property.pos
  have hlog := Real.log_nonneg (show (1 : ℝ) ≤ (((pa.1 : ℕ) ^ (pa.2 : ℕ) : ℕ) : ℝ) by
    push_cast
    exact one_le_pow₀ hp)
  unfold primePowerWeight
  positivity

private theorem term_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (v : ℝ)
    (m : ℕ) (pa : PrimePower) :
    sexticCoefficientTerm χ v m pa.1 pa.2 / (m.factorial : ℂ) =
      (primePowerWeight m pa : ℂ) * twistValue χ v pa := by
  have hχ : characterSequence χ ((pa.1 : ℕ) ^ (pa.2 : ℕ)) =
      characterSequence χ (pa.1 : ℕ) ^ (pa.2 : ℕ) := by
    simp [OrdinaryV89.characterSequence, LocalUniformity.characterSequence]
  unfold sexticCoefficientTerm primePowerWeight twistValue
  rw [hχ]
  push_cast
  ring

private theorem norm_twistValue_le_one {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (t : ℝ) (pa : PrimePower) : ‖twistValue χ t pa‖ ≤ 1 := by
  rw [twistValue, norm_mul, twist_norm, mul_one]
  exact χ.norm_le_one _

private theorem coeff_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (v : ℝ)
    (m : ℕ) :
    sexticCoefficient χ v m =
      ∑' pa : PrimePower, (primePowerWeight m pa : ℂ) * twistValue χ v pa := by
  rw [sexticCoefficient, ← tsum_div_const]
  exact tsum_congr (term_eq χ v m)

private theorem summable_weight (m : ℕ) (hm : 1 ≤ m) :
    Summable (primePowerWeight m) := by
  have h := (summable_sexticCoefficientTerm (1 : DirichletCharacter ℂ 1) 0 m hm).div_const
    (m.factorial : ℝ)
  refine h.congr fun pa => ?_
  rw [← Complex.norm_natCast (m.factorial), ← norm_div, term_eq, norm_mul, twistValue,
    norm_mul, twist_norm, mul_one, Complex.norm_real, Real.norm_of_nonneg (weight_nonneg m pa)]
  have hOne : characterSequence (1 : DirichletCharacter ℂ 1) ((pa.1 : ℕ) ^ (pa.2 : ℕ)) = 1 :=
    (ApConductor.levelOne.2.1 1).2 _
  rw [hOne, norm_one, mul_one]

private theorem summable_weight_mul {m : ℕ} (hm : 1 ≤ m) {f : PrimePower → ℂ}
    {C : ℝ} (h : ∀ pa, ‖f pa‖ ≤ C) :
    Summable (fun pa => (primePowerWeight m pa : ℂ) * f pa) := by
  apply Summable.of_norm
  apply ((summable_weight m hm).mul_right C).of_nonneg_of_le (fun _ => norm_nonneg _) _
  intro pa
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (weight_nonneg m pa)]
  exact mul_le_mul_of_nonneg_left (h pa) (weight_nonneg m pa)

/-- The series defining the positive form converges absolutely for a finite list. -/
theorem summable_positiveForm {q J : ℕ} [NeZero q]
    (χ : Fin J → DirichletCharacter ℂ q) (t : Fin J → ℝ) (d : Fin J → ℂ)
    {m : ℕ} (hm : 1 ≤ m) :
    Summable (fun pa : PrimePower => primePowerWeight m pa *
      ‖∑ j, d j * characterSequence (χ j) ((pa.1 : ℕ) ^ (pa.2 : ℕ)) *
        archimedeanTwist ((pa.2 : ℕ) * t j) (pa.1 : ℕ)‖ ^ 2) := by
  simp only [mul_assoc]
  change Summable (fun pa : PrimePower =>
    primePowerWeight m pa * ‖∑ j, d j * twistValue (χ j) (t j) pa‖ ^ 2)
  refine ((summable_weight m hm).mul_right ((∑ j, ‖d j‖) ^ 2)).of_nonneg_of_le
    (fun pa => mul_nonneg (weight_nonneg m pa) (sq_nonneg _)) (fun pa => ?_)
  apply mul_le_mul_of_nonneg_left _ (weight_nonneg m pa)
  apply pow_le_pow_left₀ (norm_nonneg _)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_twistValue_le_one _ _ _)

private theorem twistValue_mul_star {q : ℕ} [NeZero q] (χ ψ : DirichletCharacter ℂ q) (t u : ℝ)
    (pa : PrimePower) :
    twistValue χ t pa * star (twistValue ψ u pa) =
      twistValue (χ * ψ⁻¹) (t - u) pa := by
  have htwist (s r : ℝ) (p : ℕ) :
      archimedeanTwist s p * star (archimedeanTwist r p) =
        archimedeanTwist (s - r) p := by
    simp only [archimedeanTwist, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add,
      map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_sub]
    congr 1
    ring
  unfold twistValue
  simp only [star_mul', OrdinaryV89.characterSequence, LocalUniformity.characterSequence,
    MulChar.star_apply', MulChar.mul_apply]
  rw [show ((pa.2 : ℕ) : ℝ) * (t - u) =
      (pa.2 : ℕ) * t - (pa.2 : ℕ) * u by ring, ← htwist]
  ring

private theorem gram_expansion {q J : ℕ} [NeZero q] (χ : Fin J → DirichletCharacter ℂ q)
    (t : Fin J → ℝ) (d : Fin J → ℂ) {m : ℕ} (hm : 1 ≤ m) :
    (positiveForm χ t m d : ℂ) =
      ∑ j, ∑ k, d j * star (d k) * sexticCoefficient (χ j * (χ k)⁻¹) (t j - t k) m := by
  let F (j k : Fin J) (pa : PrimePower) : ℂ :=
    d j * star (d k) * ((primePowerWeight m pa : ℂ) *
      twistValue (χ j * (χ k)⁻¹) (t j - t k) pa)
  have hsum (j k : Fin J) : Summable (F j k) :=
    (summable_weight_mul hm (norm_twistValue_le_one _ _)).mul_left _
  have hpoint (pa : PrimePower) :
      ((primePowerWeight m pa *
        ‖∑ j, d j * characterSequence (χ j) ((pa.1 : ℕ) ^ (pa.2 : ℕ)) *
          archimedeanTwist ((pa.2 : ℕ) * t j) (pa.1 : ℕ)‖ ^ 2 : ℝ) : ℂ) =
        ∑ j, ∑ k, F j k pa := by
    simp only [mul_assoc]
    change (↑(primePowerWeight m pa * ‖∑ j, d j * twistValue (χ j) (t j) pa‖ ^ 2) : ℂ) = _
    push_cast
    rw [← Complex.mul_conj', ← Complex.star_def, star_sum, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    simp only [F, star_mul']
    rw [← twistValue_mul_star]
    ring
  unfold positiveForm
  rw [Complex.ofReal_tsum]
  simp only [hpoint]
  rw [Summable.tsum_finsetSum (fun j _ => summable_sum (fun k _ => hsum j k))]
  apply Finset.sum_congr rfl
  intro j _
  rw [Summable.tsum_finsetSum (fun k _ => hsum j k)]
  simp only [F, tsum_mul_left, ← coeff_eq]

private theorem norm_coeff_symm {q : ℕ} [NeZero q] (χ ψ : DirichletCharacter ℂ q)
    (t u : ℝ) (m : ℕ) :
    ‖sexticCoefficient (χ * ψ⁻¹) (t - u) m‖ =
      ‖sexticCoefficient (ψ * χ⁻¹) (u - t) m‖ := by
  rw [coeff_eq, coeff_eq, ← norm_star (∑' pa : PrimePower,
    (primePowerWeight m pa : ℂ) * twistValue (ψ * χ⁻¹) (u - t) pa)]
  simp only [Complex.star_def, Complex.conj_tsum]
  congr 1
  apply tsum_congr
  intro pa
  rw [← twistValue_mul_star, ← twistValue_mul_star]
  simp only [map_mul, Complex.conj_ofReal, ← Complex.star_def, star_star]
  ring

private theorem positiveForm_le_of_rows {q J : ℕ} [NeZero q]
    (χ : Fin J → DirichletCharacter ℂ q) (t : Fin J → ℝ) (d : Fin J → ℂ)
    {m : ℕ} (hm : 1 ≤ m) {R : ℝ}
    (hrow : ∀ j, ∑ k, ‖sexticCoefficient (χ j * (χ k)⁻¹) (t j - t k) m‖ ≤ R) :
    positiveForm χ t m d ≤ R * ∑ j, ‖d j‖ ^ 2 := by
  let A (j k : Fin J) := ‖sexticCoefficient (χ j * (χ k)⁻¹) (t j - t k) m‖
  let S := ∑ j, ∑ k, ‖d j‖ ^ 2 * A j k
  have hS : S ≤ R * ∑ j, ‖d j‖ ^ 2 := by
    unfold S
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rw [← Finset.mul_sum, mul_comm R]
    exact mul_le_mul_of_nonneg_left (hrow j) (sq_nonneg _)
  have hswap : ∑ j, ∑ k, ‖d k‖ ^ 2 * A j k = S := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    rw [show A k j = A j k from norm_coeff_symm _ _ _ _ _]
  apply le_trans _ hS
  have hpos : 0 ≤ positiveForm χ t m d := tsum_nonneg fun pa =>
    mul_nonneg (weight_nonneg m pa) (sq_nonneg _)
  rw [← Real.norm_of_nonneg hpos, ← Complex.norm_real, gram_expansion χ t d hm]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ j, ∑ k, ‖d j‖ * ‖d k‖ * A j k := by
      apply Finset.sum_le_sum
      intro j _
      refine (norm_sum_le _ _).trans (le_of_eq ?_)
      simp only [norm_mul, norm_star, A]
    _ ≤ ∑ j, ∑ k, ((‖d j‖ ^ 2 + ‖d k‖ ^ 2) / 2) * A j k := by
      gcongr with j _ k _
      nlinarith [sq_nonneg (‖d j‖ - ‖d k‖)]
    _ = S := by
      simp_rw [div_mul_eq_mul_div, add_mul, add_div, Finset.sum_add_distrib,
        ← Finset.sum_div, hswap]
      change S / 2 + S / 2 = S
      ring

private theorem weight_le_geometric (m : ℕ) (pa : PrimePower) :
    primePowerWeight m pa ≤ (2 / 3 : ℝ) ^ m * (3 / 4 : ℝ) ^ (pa.2 : ℕ) := by
  let p : ℝ := ((pa.1 : ℕ) : ℝ)
  let a : ℕ := pa.2
  let x : ℝ := p ^ a
  have hp : 2 ≤ p := by dsimp [p]; exact_mod_cast pa.1.property.two_le
  have hp₀ : 0 < p := by linarith
  have hx : 0 < x := pow_pos hp₀ _
  have hx₁ : 1 ≤ x := one_le_pow₀ (by linarith)
  have ha : (1 : ℝ) ≤ a := by exact_mod_cast pa.2.pos
  have hfac : 0 < (m.factorial : ℝ) := by positivity
  have hexp := Real.pow_div_factorial_le_exp ((3 / 2 : ℝ) * Real.log x)
    (mul_nonneg (by norm_num) (Real.log_nonneg hx₁)) m
  rw [mul_pow] at hexp
  have hlog : Real.log x ^ m / (m.factorial : ℝ) ≤
      (2 / 3 : ℝ) ^ m * x ^ (3 / 2 : ℝ) := by
    rw [Real.rpow_def_of_pos hx, mul_comm (Real.log x)]
    calc
      _ = (2 / 3 : ℝ) ^ m * ((3 / 2 : ℝ) ^ m * Real.log x ^ m / (m.factorial : ℝ)) := by
        rw [← mul_div_assoc, ← mul_assoc, ← mul_pow]
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left hexp (by positivity)
  have hpow : p ^ (-(1 / 2) : ℝ) ≤ 3 / 4 := by
    refine (Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 2) hp (by norm_num)).trans ?_
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← Real.sqrt_eq_rpow]
    rw [inv_le_iff_one_le_mul₀ (Real.sqrt_pos.2 (by norm_num))]
    have hs : (4 / 3 : ℝ) ≤ Real.sqrt 2 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]
      norm_num
    linarith
  calc
    primePowerWeight m pa = (Real.log x ^ m / m.factorial) / ((a : ℝ) * x ^ 2) := by
      unfold primePowerWeight
      push_cast
      rw [mul_comm 2 (pa.2 : ℕ), pow_mul]
      dsimp [x, p, a]
      ring
    _ ≤ (Real.log x ^ m / m.factorial) / x ^ 2 := by
      exact div_le_div_of_nonneg_left (div_nonneg (pow_nonneg (Real.log_nonneg hx₁) _) hfac.le)
        (by positivity) (le_mul_of_one_le_left (by positivity) ha)
    _ ≤ ((2 / 3 : ℝ) ^ m * x ^ (3 / 2 : ℝ)) / x ^ 2 :=
      div_le_div_of_nonneg_right hlog (by positivity)
    _ = (2 / 3 : ℝ) ^ m * (p ^ (-(1 / 2) : ℝ)) ^ a := by
      rw [mul_div_assoc, ← Real.rpow_ofNat, ← Real.rpow_sub hx]
      rw [show (3 / 2 : ℝ) - 2 = -(1 / 2) by norm_num]
      dsimp [x]
      rw [← Real.rpow_natCast_mul hp₀.le, mul_comm (a : ℝ), Real.rpow_mul_natCast hp₀.le]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hpow _) (by positivity)

private theorem primeFactors_card_le {q : ℕ} [NeZero q] :
    (q.primeFactors.card : ℝ) ≤ Real.log (q : ℝ) / Real.log 2 := by
  have hprod : 2 ^ q.primeFactors.card ≤ q := by
    calc
      _ = ∏ _p ∈ q.primeFactors, (2 : ℕ) := by simp
      _ ≤ ∏ p ∈ q.primeFactors, p :=
        Finset.prod_le_prod fun p hp => (Nat.mem_primeFactors.mp hp).1.two_le
      _ ≤ q := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q)) (Nat.prod_primeFactors_dvd q)
  have hlog := Real.log_le_log (show (0 : ℝ) < 2 ^ q.primeFactors.card by positivity)
    (by exact_mod_cast hprod : (2 : ℝ) ^ q.primeFactors.card ≤ q)
  rw [Real.log_pow] at hlog
  exact (le_div_iff₀ (Real.log_pos (by norm_num))).mpr hlog

private theorem geometric_tsum_pnat :
    Summable (fun a : ℕ+ => (3 / 4 : ℝ) ^ (a : ℕ)) ∧
      (∑' a : ℕ+, (3 / 4 : ℝ) ^ (a : ℕ)) = 3 := by
  have h := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4)
    (by norm_num : (3 / 4 : ℝ) < 1)).mul_right (3 / 4 : ℝ)
  have he (n : ℕ) : ((Equiv.pnatEquivNat.symm n : ℕ+) : ℕ) = n + 1 := rfl
  have hpow (n : ℕ) : (3 / 4 : ℝ) ^ ((Equiv.pnatEquivNat.symm n : ℕ+) : ℕ) =
      (3 / 4 : ℝ) ^ n * (3 / 4) := by rw [he, pow_succ]
  constructor
  · exact Equiv.pnatEquivNat.symm.summable_iff.mp (h.congr fun n => (hpow n).symm)
  · rw [← Equiv.pnatEquivNat.symm.tsum_eq]
    simp_rw [hpow]
    rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num

private theorem badPrime_weight {q : ℕ} [NeZero q] {m : ℕ} (hm : 1 ≤ m) :
    (∑' pa : PrimePower, if (pa.1 : ℕ) ∣ q then primePowerWeight m pa else 0) ≤
      (q.primeFactors.card : ℝ) * (3 * (2 / 3 : ℝ) ^ m) := by
  let f (pa : PrimePower) := if (pa.1 : ℕ) ∣ q then primePowerWeight m pa else 0
  have hf₀ : 0 ≤ f := fun pa => by dsimp [f]; split <;> simp [weight_nonneg]
  have hfs : Summable f :=
    (summable_weight m hm).of_nonneg_of_le hf₀ fun pa => by
      dsimp [f]
      split <;> simp [weight_nonneg]
  have hrows := ((summable_prod_of_nonneg hf₀).mp hfs).1
  let s : Set Nat.Primes := {p | (p : ℕ) ∣ q}
  let e : s ≃ q.primeFactors :=
    { toFun := fun p => ⟨p.val.val, Nat.mem_primeFactors.mpr
        ⟨p.val.property, p.property, NeZero.ne q⟩⟩
      invFun := fun p => ⟨⟨p.val, (Nat.mem_primeFactors.mp p.property).1⟩,
        (Nat.mem_primeFactors.mp p.property).2.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hsupport : Function.support (fun p => ∑' a, f (p, a)) ⊆ s := by
    intro p hp
    by_contra hn
    exact hp (by simp [f, show ¬ (p : ℕ) ∣ q from hn])
  change (∑' pa, f pa) ≤ _
  rw [hfs.tsum_prod' hrows, ← tsum_subtype_eq_of_support_subset hsupport,
    ← e.symm.tsum_eq, tsum_fintype]
  calc
    _ ≤ ∑ _p : q.primeFactors, 3 * (2 / 3 : ℝ) ^ m := by
      apply Finset.sum_le_sum
      intro p _
      let p' := (e.symm p).val
      change (∑' a : ℕ+, f (p', a)) ≤ _
      calc
        _ ≤ ∑' a : ℕ+, (2 / 3 : ℝ) ^ m * (3 / 4 : ℝ) ^ (a : ℕ) :=
          (hrows p').tsum_le_tsum
            (fun a => by
              dsimp [f]
              split
              · exact weight_le_geometric m (p', a)
              · positivity)
            (geometric_tsum_pnat.1.mul_left _)
        _ = _ := by rw [tsum_mul_left, geometric_tsum_pnat.2, mul_comm]
    _ = _ := by simp

private theorem primitive_error {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (v : ℝ)
    {m : ℕ} (hm : 1 ≤ m) :
    letI : NeZero χ.conductor := ⟨fun h =>
      NeZero.ne q (conductor_eq_zero_iff_level_eq_zero.mp h)⟩
    ‖sexticCoefficient χ v m - sexticCoefficient χ.primitiveCharacter v m‖ ≤
      (q.primeFactors.card : ℝ) * (3 * (2 / 3 : ℝ) ^ m) := by
  letI : NeZero χ.conductor := ⟨fun h =>
    NeZero.ne q (conductor_eq_zero_iff_level_eq_zero.mp h)⟩
  let f (pa : PrimePower) : ℂ := (primePowerWeight m pa : ℂ) * twistValue χ v pa
  let g (pa : PrimePower) : ℂ :=
    (primePowerWeight m pa : ℂ) * twistValue χ.primitiveCharacter v pa
  have hbound (pa : PrimePower) :
      ‖f pa - g pa‖ ≤ if (pa.1 : ℕ) ∣ q then primePowerWeight m pa else 0 := by
    by_cases hp : (pa.1 : ℕ) ∣ q
    · have hz : characterSequence χ (pa.1 : ℕ) = 0 :=
        χ.map_nonunit (fun hu => (pa.1.property.coprime_iff_not_dvd.mp
          ((ZMod.isUnit_iff_coprime _ _).mp hu)) hp)
      have hzpow : characterSequence χ ((pa.1 : ℕ) ^ (pa.2 : ℕ)) = 0 := by
        simp only [OrdinaryV89.characterSequence, LocalUniformity.characterSequence,
          Nat.cast_pow, map_pow]
        rw [show χ (pa.1 : ℕ) = 0 from hz, zero_pow pa.2.ne_zero]
      have hf : f pa = 0 := by simp [f, twistValue, hzpow]
      rw [hf, zero_sub, norm_neg, ite_eq_left hp]
      simp only [g, norm_mul, Complex.norm_real, Real.norm_of_nonneg (weight_nonneg m pa)]
      exact mul_le_of_le_one_right (weight_nonneg m pa) (norm_twistValue_le_one _ _ _)
    · have hc : IsCoprime ((pa.1 : ℕ) : ℤ) (q : ℤ) :=
        Nat.isCoprime_iff_coprime.mpr (pa.1.property.coprime_iff_not_dvd.mpr hp)
      have he := χ.primitiveCharacter_apply_of_isCoprime hc
      have hχ : characterSequence χ.primitiveCharacter ((pa.1 : ℕ) ^ (pa.2 : ℕ)) =
          characterSequence χ ((pa.1 : ℕ) ^ (pa.2 : ℕ)) := by
        simp only [OrdinaryV89.characterSequence, LocalUniformity.characterSequence,
          Nat.cast_pow, map_pow]
        exact congrArg (fun z : ℂ => z ^ (pa.2 : ℕ)) (by exact_mod_cast he)
      have hfg : f pa = g pa := by simp [f, g, twistValue, hχ]
      simp [hfg, hp]
  have hn : Summable (fun pa => ‖f pa - g pa‖) :=
    (summable_weight m hm).of_nonneg_of_le (fun _ => norm_nonneg _) (fun pa =>
      (hbound pa).trans (by split <;> simp [weight_nonneg]))
  have hs : Summable (fun pa : PrimePower =>
      if (pa.1 : ℕ) ∣ q then primePowerWeight m pa else 0) :=
    (summable_weight m hm).of_nonneg_of_le
      (fun pa => by split <;> simp [weight_nonneg])
      (fun pa => by split <;> simp [weight_nonneg])
  rw [coeff_eq, coeff_eq]
  change ‖(∑' pa, f pa) - (∑' pa, g pa)‖ ≤ _
  rw [← (summable_weight_mul hm (norm_twistValue_le_one χ v)).tsum_sub
    (summable_weight_mul hm (norm_twistValue_le_one χ.primitiveCharacter v))]
  exact (norm_tsum_le_tsum_norm hn).trans
    ((hn.tsum_le_tsum hbound hs).trans (badPrime_weight hm))

private def inducingPair {q : ℕ} (χ : DirichletCharacter ℂ q) :
    Σ n : ℕ, DirichletCharacter ℂ n := ⟨χ.conductor, χ.primitiveCharacter⟩

private theorem inducingPair_injective {q : ℕ} :
    Function.Injective (inducingPair (q := q)) := by
  classical
  let inflate (p : Σ n : ℕ, DirichletCharacter ℂ n) : DirichletCharacter ℂ q :=
    if h : p.1 ∣ q then changeLevel h p.2 else 1
  have hi (χ : DirichletCharacter ℂ q) : inflate (inducingPair χ) = χ := by
    unfold inflate inducingPair
    rw [dite_eq_left χ.conductor_dvd_level, χ.changeLevel_primitiveCharacter]
  intro χ ψ h
  simpa only [hi] using congrArg inflate h

private theorem exceptional_count {q J : ℕ} [NeZero q] {V : ℝ}
    {χ : Fin J → DirichletCharacter ℂ q} {t : Fin J → ℝ} (hl : TwistList V χ t)
    (j : Fin J) :
    letI := Classical.propDecidable
    (Finset.univ.filter (fun k =>
      sexticExceptional (χ j * (χ k)⁻¹).primitiveCharacter (t j - t k))).card ≤ 10 := by
  classical
  let E := Finset.univ.filter (fun k =>
    sexticExceptional (χ j * (χ k)⁻¹).primitiveCharacter (t j - t k))
  let A (k : Fin J) := inducingPair (χ j * (χ k)⁻¹)
  have hE (k : E) : A k ∈ sexticExceptionalCharacters ∧ |t j - t k| ≤ 2 :=
    (Finset.mem_filter.mp k.property).2
  have hlo (k : E) : 0 ≤ t j - t k + 2 := by
    linarith [(abs_le.mp (hE k).2).1]
  have hhi (k : E) : ⌊t j - t k + 2⌋₊ < 5 := by
    apply (Nat.floor_lt (hlo k)).mpr
    norm_num
    linarith [(abs_le.mp (hE k).2).2]
  let first : Σ n : ℕ, DirichletCharacter ℂ n := ⟨1, 1⟩
  let label (k : E) : Bool × Fin 5 :=
    (decide (A k = first), ⟨⌊t j - t k + 2⌋₊, hhi k⟩)
  have hinj : Function.Injective label := by
    intro k l h
    have hbool := congrArg Prod.fst h
    change decide (A k = first) = decide (A l = first) at hbool
    have hchars : A k = A l := by
      by_cases hk : A k = first
      · have hl' : A l = first := by simpa [hk, eq_comm] using hbool
        exact hk.trans hl'.symm
      · have hl' : A l ≠ first := by simpa [hk, eq_comm] using hbool
        have hk' := (hE k).1
        have hl'' := (hE l).1
        change A k ∈ ({first, ⟨3, epsilonThree⟩} : Set _) at hk'
        change A l ∈ ({first, ⟨3, epsilonThree⟩} : Set _) at hl''
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, hk, hl', false_or] at hk' hl''
        exact hk'.trans hl''.symm
    have hχ : χ k = χ l := by
      have hkl := inducingPair_injective hchars
      simpa using hkl
    apply Subtype.ext
    by_contra hne
    have hsep := hl.2.2 k l hne hχ
    have hfloor := congrArg (fun z : Bool × Fin 5 => z.2.val) h
    change ⌊t j - t k + 2⌋₊ = ⌊t j - t l + 2⌋₊ at hfloor
    have hk₁ := Nat.floor_le (hlo k)
    have hl₁ := Nat.floor_le (hlo l)
    have hk₂ := Nat.lt_floor_add_one (t j - t k + 2)
    have hl₂ := Nat.lt_floor_add_one (t j - t l + 2)
    rw [hfloor] at hk₁ hk₂
    rw [le_abs] at hsep
    rcases hsep with hs | hs <;> linarith
  have hcard := Fintype.card_le_of_injective label hinj
  rw [Fintype.card_coe, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] at hcard
  exact hcard

private theorem height_le_kernelLog {q J : ℕ} [NeZero q] {V : ℝ}
    {χ : Fin J → DirichletCharacter ℂ q} {t : Fin J → ℝ} (hl : TwistList V χ t)
    (j k : Fin J) :
    Real.log (sexticHeight (χ j * (χ k)⁻¹).primitiveCharacter (t j - t k)) ≤
      kernelLog q V := by
  let ψ := (χ j * (χ k)⁻¹).primitiveCharacter
  have hψ₀ : 0 < ψ.conductor := by
    have hq := (χ j * (χ k)⁻¹).conductor_dvd_level
    rw [(isPrimitive_def _).mp (primitiveCharacter_isPrimitive (χ j * (χ k)⁻¹))]
    exact Nat.pos_of_ne_zero (fun h => NeZero.ne q (by simpa [h] using hq))
  have hψq : ψ.conductor ≤ q := by
    rw [(isPrimitive_def _).mp (primitiveCharacter_isPrimitive (χ j * (χ k)⁻¹))]
    exact Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q)) (conductor_dvd_level _)
  have hv : |t j - t k| ≤ 2 * V := by
    calc
      _ ≤ |t j| + |t k| := abs_sub _ _
      _ ≤ _ := by linarith [hl.2.1 j, hl.2.1 k]
  change Real.log (2 * (ψ.conductor : ℝ) * (3 + |t j - t k|)) ≤ _
  unfold kernelLog
  exact Real.log_le_log (by positivity) (by gcongr)

private theorem sparse_scale {P : ℝ} (hP : 1 ≤ P) {m : ℕ}
    (hm : m = ⌊Real.log P⌋₊) (hm₁ : 1 ≤ m) :
    P ^ thetaCircle ≤ Real.exp ((8 / 10 ^ 8 : ℝ) * m) := by
  rw [Real.rpow_def_of_pos (by linarith)]
  apply Real.exp_le_exp.mpr
  have hy := Nat.lt_floor_add_one (Real.log P)
  rw [← hm] at hy
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm₁
  unfold thetaCircle rho0
  linarith

private theorem inverse_index_bound (m : ℕ) (hm : 1 ≤ m) {a : ℝ} (ha : 0 < a) :
    Real.exp (-a * m) ≤ a⁻¹ / (m : ℝ) := by
  have hm₀ : 0 < (m : ℝ) := by exact_mod_cast hm
  have ham : 0 < a * m := by positivity
  rw [neg_mul, Real.exp_neg, inv_div_left, mul_comm (m : ℝ)]
  exact (inv_le_inv₀ (Real.exp_pos _) ham).mpr (by linarith [Real.add_one_le_exp (a * m)])

private theorem geometric_decay (m : ℕ) :
    (2 / 3 : ℝ) ^ m ≤ Real.exp (-(1 / 3 : ℝ) * m) := by
  rw [mul_comm, Real.exp_nat_mul]
  apply pow_le_pow_left₀ (by norm_num)
  linarith [Real.add_one_le_exp (-(1 / 3 : ℝ))]

theorem positive_form_bound : Spec.positiveFormBound := by
  obtain ⟨m₀, hm₀, hmoment⟩ := SexticMoment.prime_power_coefficients
  obtain ⟨C, hC, htrivial⟩ := sexticCoefficient_principal_bound
  let δ : ℝ := 4 / 10 ^ 7
  let B : ℝ := 3 / Real.log 2
  have hδ : 0 < δ := by norm_num [δ]
  have hB : 0 < B := div_pos (by norm_num) (Real.log_pos (by norm_num))
  refine ⟨10 * C + δ⁻¹ + 4 * B, max 2 (Real.exp m₀), by positivity, le_max_left .., ?_⟩
  intro P hP q J inst V χ t hlist hsparse d
  dsimp only
  let m := ⌊Real.log P⌋₊
  have hP₁ : 1 ≤ P := by linarith [le_max_left (2 : ℝ) (Real.exp m₀)]
  have hm : m₀ ≤ m := Nat.le_floor (by
    rw [← Real.log_exp (m₀ : ℝ)]
    exact Real.log_le_log (Real.exp_pos _) ((le_max_right ..).trans hP))
  have hm₁ := hm₀.trans hm
  have hscale := sparse_scale (m := m) hP₁ rfl hm₁
  have hheight : kernelLog q V ≤ Real.exp ((1 / 10 ^ 7 : ℝ) * m) := by
    refine hsparse.1.trans (hscale.trans (Real.exp_le_exp.mpr ?_))
    exact mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg m)
  have hq : Real.log (q : ℝ) ≤ Real.exp ((8 / 10 ^ 8 : ℝ) * m) := by
    refine (Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)) ?_).trans
      (hsparse.1.trans hscale)
    have hV := hlist.1
    have hqpos : 0 < (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    nlinarith
  have hnormal :
      (J : ℝ) * Real.exp (-(5 / 10 ^ 7 : ℝ) * m) ≤ δ⁻¹ / (m : ℝ) := by
    refine (mul_le_mul_of_nonneg_right (hsparse.2.trans hscale) (by positivity)).trans ?_
    rw [← Real.exp_add]
    refine (Real.exp_le_exp.mpr ?_).trans (inverse_index_bound m hm₁ hδ)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by norm_num [δ]) (Nat.cast_nonneg m)
  let err := (q.primeFactors.card : ℝ) * (3 * (2 / 3 : ℝ) ^ m)
  have herr : (J : ℝ) * err ≤ 4 * B / (m : ℝ) := by
    have hcard : (q.primeFactors.card : ℝ) * 3 ≤
        B * Real.exp ((8 / 10 ^ 8 : ℝ) * m) := by
      have hh := primeFactors_card_le (q := q)
      calc
        _ ≤ (Real.log (q : ℝ) / Real.log 2) * 3 :=
          mul_le_mul_of_nonneg_right hh (by norm_num)
        _ = B * Real.log (q : ℝ) := by dsimp [B]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hq hB.le
    calc
      _ = (J : ℝ) * ((q.primeFactors.card : ℝ) * 3 * (2 / 3 : ℝ) ^ m) := by
        dsimp [err]; ring
      _ ≤ Real.exp ((8 / 10 ^ 8 : ℝ) * m) *
          (B * Real.exp ((8 / 10 ^ 8 : ℝ) * m) * Real.exp (-(1 / 3 : ℝ) * m)) := by
        apply mul_le_mul (hsparse.2.trans hscale) _ (by positivity) (by positivity)
        exact mul_le_mul hcard (geometric_decay m) (by positivity) (by positivity)
      _ = B * Real.exp (((8 / 10 ^ 8 : ℝ) + 8 / 10 ^ 8 - 1 / 3) * m) := by
        let x : ℝ := (8 / 10 ^ 8 : ℝ) * m
        let y : ℝ := -(1 / 3 : ℝ) * m
        calc
          _ = B * (Real.exp x * Real.exp x * Real.exp y) := by
            change Real.exp x * (B * Real.exp x * Real.exp y) = _
            ring
          _ = _ := by
            rw [← Real.exp_add, ← Real.exp_add]
            congr 2
            dsimp [x, y]
            ring
      _ ≤ B * Real.exp (-(1 / 4 : ℝ) * m) := by
        apply mul_le_mul_of_nonneg_left _ hB.le
        apply Real.exp_le_exp.mpr
        exact mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg m)
      _ ≤ _ := by
        convert mul_le_mul_of_nonneg_left
          (inverse_index_bound m hm₁ (show (0 : ℝ) < 1 / 4 by norm_num)) hB.le using 1
        norm_num
        ring
  apply positiveForm_le_of_rows χ t d hm₁
  intro j
  classical
  let E := Finset.univ.filter (fun k =>
    sexticExceptional (χ j * (χ k)⁻¹).primitiveCharacter (t j - t k))
  calc
    _ ≤ ∑ k : Fin J, ((if k ∈ E then C / (m : ℝ) else 0) +
        Real.exp (-(5 / 10 ^ 7 : ℝ) * m) + err) := by
      apply Finset.sum_le_sum
      intro k _
      let ξ := χ j * (χ k)⁻¹
      let ψ := ξ.primitiveCharacter
      let v := t j - t k
      obtain ⟨hn, hψ, _, _⟩ := ApConductor.primitiveInducing q ξ
      let _ : NeZero ξ.conductor := ⟨hn⟩
      have hb : ‖sexticCoefficient ξ v m - sexticCoefficient ψ v m‖ ≤ err :=
        primitive_error ξ v hm₁
      have hc : ‖sexticCoefficient ψ v m‖ ≤
          (if k ∈ E then C / (m : ℝ) else 0) + Real.exp (-(5 / 10 ^ 7 : ℝ) * m) := by
        by_cases hk : k ∈ E
        · rw [ite_eq_left hk]
          exact ((norm_sexticCoefficient_le_principal ψ v m hm₁).trans (htrivial m hm₁)).trans
            (le_add_of_nonneg_right (Real.exp_pos _).le)
        · rw [ite_eq_right hk, zero_add]
          exact hmoment m hm ψ v hψ (fun he => hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩))
            ((height_le_kernelLog hlist j k).trans hheight)
      calc
        ‖sexticCoefficient ξ v m‖ = ‖(sexticCoefficient ξ v m -
            sexticCoefficient ψ v m) + sexticCoefficient ψ v m‖ := by rw [sub_add_cancel]
        _ ≤ _ := (norm_add_le _ _).trans (by linarith)
    _ = (E.card : ℝ) * (C / (m : ℝ)) +
        (J : ℝ) * Real.exp (-(5 / 10 ^ 7 : ℝ) * m) + (J : ℝ) * err := by
      simp [Finset.sum_add_distrib]
    _ ≤ (10 * C + δ⁻¹ + 4 * B) / (m : ℝ) := by
      have hcard : (E.card : ℝ) ≤ 10 := by exact_mod_cast exceptional_count hlist j
      rw [add_div, add_div, mul_div_assoc]
      linarith [mul_le_mul_of_nonneg_right hcard (show 0 ≤ C / (m : ℝ) by positivity)]

end
end OrdinaryV89.SexticPositiveForm
