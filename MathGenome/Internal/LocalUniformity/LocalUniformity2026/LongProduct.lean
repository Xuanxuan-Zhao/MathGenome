import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.LongProduct
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Tail
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Chars
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ModelData
import Batteries.Tactic.OpenPrivate

open Filter Finset
open scoped BigOperators Topology Classical

namespace LocalUniformity.LongProduct

noncomputable section

open LongProductSpec (admissibleLevel)

abbrev twistedModel := @LongProductSpec.twistedModel
abbrev eulerFactor := LongProductSpec.eulerFactor
abbrev dyadicMean := LongProductSpec.dyadicMean

private theorem twist_mul (t : ℝ) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    archimedeanTwist t (m * n) = archimedeanTwist t m * archimedeanTwist t n := by
  unfold archimedeanTwist
  rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity), Complex.ofReal_add,
    mul_add, Complex.exp_add]

private theorem twist_one (t : ℝ) : archimedeanTwist t 1 = 1 := by
  simp [archimedeanTwist]

private theorem twist_pow (t : ℝ) {p : ℕ} (hp : 0 < p) (b : ℕ) :
    archimedeanTwist t (p ^ b) = archimedeanTwist t p ^ b := by
  induction b with
  | zero => simp [twist_one]
  | succ b ih => rw [pow_succ, twist_mul t (pow_pos hp _) hp, ih, pow_succ]

private theorem twist_conj (t : ℝ) (n : ℕ) :
    conjugate (archimedeanTwist t n) = archimedeanTwist (-t) n := by
  unfold conjugate archimedeanTwist
  rw [show star (Complex.exp _) = Complex.exp (star
    ((t : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ))) from (Complex.exp_conj _).symm]
  congr 1
  change (starRingEnd ℂ) _ = _
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
  ring

private theorem twist_norm (t : ℝ) (n : ℕ) : ‖archimedeanTwist t n‖ = 1 := by
  simp only [archimedeanTwist, Complex.norm_exp, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, zero_mul, sub_zero, Real.exp_zero]

private theorem twist_cancel (t : ℝ) (n : ℕ) :
    archimedeanTwist t n * archimedeanTwist (-t) n = 1 := by
  rw [← twist_conj]
  change _ * (starRingEnd ℂ) _ = _
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, twist_norm]
  norm_num

private theorem char_mul {q : ℕ} [NeZero q] (ξ : DirichletCharacter ℂ q) (m n : ℕ) :
    characterSequence ξ (m * n) = characterSequence ξ m * characterSequence ξ n := by
  simp [characterSequence, Nat.cast_mul]

private theorem char_pow {q : ℕ} [NeZero q] (ξ : DirichletCharacter ℂ q) (p b : ℕ) :
    characterSequence ξ (p ^ b) = characterSequence ξ p ^ b := by
  simp [characterSequence, Nat.cast_pow]

private theorem model_values {q Q : ℕ} [NeZero q] [NeZero Q]
    (R : ℝ) (f : ArithmeticSequence) (ξ : DirichletCharacter ℂ q)
    (τ : ℝ) (h : q ∣ Q) (hf : OneBounded f) :
    twistedModel R f ξ τ h 1 = 1 ∧ CoprimeMultiplicative (twistedModel R f ξ τ h) ∧
      OneBounded (twistedModel R f ξ τ h) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [LongProductSpec.twistedModel, ModelData.model_one, characterSequence, twist_one, conjugate]
  · intro m n hm hn hmn
    unfold twistedModel LongProductSpec.twistedModel
    have hg : modelSequence R f ξ τ (m * n) =
        modelSequence R f ξ τ m * modelSequence R f ξ τ n :=
      ModelData.model_multiplicative R f ξ τ m n hm hn hmn
    rw [hg,
      char_mul, twist_mul _ hm hn]
    simp only [conjugate, star_mul']
    ring
  · intro n hn
    unfold twistedModel LongProductSpec.twistedModel
    simp only [norm_mul, twist_norm, mul_one, conjugate, norm_star]
    exact (mul_le_of_le_one_right (norm_nonneg _)
      ((DirichletCharacter.changeLevel h ξ).norm_le_one _)).trans
        (ModelData.model_one_bounded R f ξ τ hf n hn)

private theorem prime_coprime {p Q : ℕ} (hp : p.Prime) (hd : ¬ p ∣ Q) :
    IsCoprime (p : ℤ) (Q : ℤ) :=
  Int.isCoprime_iff_nat_coprime.mpr (by simpa using hp.coprime_iff_not_dvd.mpr hd)

private theorem induced_at_prime {q Q p : ℕ} [NeZero q] [NeZero Q]
    (ξ : DirichletCharacter ℂ q) (h : q ∣ Q) (hp : p.Prime) (hd : ¬ p ∣ Q) :
    characterSequence (DirichletCharacter.changeLevel h ξ) p = characterSequence ξ p := by
  simpa [characterSequence] using (Chars.induction h ξ (p : ℤ)).2.1 (prime_coprime hp hd)

private theorem model_rough_pow {q Q p : ℕ} [NeZero q] [NeZero Q]
    (R : ℝ) (f : ArithmeticSequence) (ξ : DirichletCharacter ℂ q)
    (τ : ℝ) (h : q ∣ Q) (hf : OneBounded f)
    (hp : p.Prime) (hR : R < (p : ℝ)) (hd : ¬ p ∣ Q) (b : ℕ) :
    twistedModel R f ξ τ h (p ^ b) = 1 := by
  by_cases hb : b = 0
  · simpa [hb] using (model_values R f ξ τ h hf).1
  unfold twistedModel LongProductSpec.twistedModel
  have hg : modelSequence R f ξ τ (p ^ b) =
      if (p : ℝ) ≤ R then f (p ^ b) else characterTwist ξ τ p ^ b :=
    ModelData.model_prime_pow R f ξ τ p b hp (Nat.pos_of_ne_zero hb)
  rw [hg,
    ite_eq_right (not_le.mpr hR), char_pow, induced_at_prime ξ h hp hd, twist_pow _ hp.pos]
  rw [characterTwist, conjugate]
  change (_ * _) ^ _ * (starRingEnd ℂ) (_ ^ _) * _ = _
  rw [map_pow, ← mul_pow, ← mul_pow]
  have hu : IsUnit (p : ZMod q) := (ZMod.isUnit_iff_coprime _ _).mpr
    (hp.coprime_iff_not_dvd.mpr (fun hq => hd (hq.trans h)))
  have hnorm : ‖characterSequence ξ p‖ = 1 := by
    obtain ⟨u, hu⟩ := hu
    simp [characterSequence, ← hu]
  have hc : characterSequence ξ p * (starRingEnd ℂ) (characterSequence ξ p) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
    norm_num
  rw [show characterSequence ξ p * archimedeanTwist τ p * (starRingEnd ℂ) (characterSequence ξ p) *
      archimedeanTwist (-τ) p =
      (characterSequence ξ p * (starRingEnd ℂ) (characterSequence ξ p)) *
        (archimedeanTwist τ p * archimedeanTwist (-τ) p) by ring,
    hc, twist_cancel, mul_one, one_pow]

theorem divisorCoefficients : LongProductSpec.divisorCoefficientsStatement := by
  intro R a h1 ha hb hr
  let A : ArithmeticFunction ℂ := ⟨fun n => if n = 0 then 0 else a n, by simp⟩
  let U : ArithmeticFunction ℂ := A * ArithmeticFunction.moebius
  have hA : A.IsMultiplicative := ArithmeticFunction.IsMultiplicative.iff_ne_zero.mpr
    ⟨by simpa [A] using h1, fun {m n} hm hn hc => by
      simpa [A, hm, hn, mul_ne_zero hm hn] using
        ha m n (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hn) hc⟩
  have hU : U.IsMultiplicative := hA.mul ArithmeticFunction.isMultiplicative_moebius.intCast
  have hconv (n : ℕ) (hn : 0 < n) : a n = ∑ d ∈ n.divisors, U d := by
    have he : U * (ArithmeticFunction.zeta : ArithmeticFunction ℂ) = A := by
      simp [U, mul_assoc, ArithmeticFunction.coe_moebius_mul_coe_zeta]
    rw [← ArithmeticFunction.coe_mul_zeta_apply, he]
    simp [A, hn.ne']
  have hlocal (p b : ℕ) (hp : p.Prime) :
      U (p ^ (b + 1)) = a (p ^ (b + 1)) - a (p ^ b) := by
    have h₁ := hconv (p ^ (b + 1)) (pow_pos hp.pos _)
    have h₂ := hconv (p ^ b) (pow_pos hp.pos _)
    rw [Nat.sum_divisors_prime_pow hp, Finset.sum_range_succ] at h₁
    rw [Nat.sum_divisors_prime_pow hp] at h₂
    linear_combination -h₁ + h₂
  refine ⟨U, hU.1, fun m n _ _ hmn => hU.map_mul_of_coprime hmn, ?_, ?_, hlocal, hconv⟩
  · intro n hn
    by_cases hn0 : n = 0
    · simp [hn0]
    have hn' : ∃ p ∈ n.primeFactors, R < (p : ℝ) := by
      change ¬ (0 < n ∧ ∀ p ∈ n.primeFactors, (p : ℝ) ≤ R) at hn
      push Not at hn
      exact hn (Nat.pos_of_ne_zero hn0)
    obtain ⟨p, hp, hpr⟩ := hn'
    obtain ⟨b, hb'⟩ := Nat.exists_eq_succ_of_ne_zero
      (Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization]))
    rw [hU.multiplicative_factorization U hn0, Nat.prod_factorization_eq_prod_primeFactors]
    apply Finset.prod_eq_zero hp
    rw [hb', hlocal p b (Nat.prime_of_mem_primeFactors hp),
      hr p _ (Nat.prime_of_mem_primeFactors hp) hpr,
      hr p _ (Nat.prime_of_mem_primeFactors hp) hpr, sub_self]
  · intro n
    by_cases hn0 : n = 0
    · simp [hn0]
    rw [hU.multiplicative_factorization U hn0, Nat.prod_factorization_eq_prod_primeFactors,
      norm_prod, ← Finset.prod_const]
    apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    obtain ⟨b, hb'⟩ := Nat.exists_eq_succ_of_ne_zero (Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization]))
    rw [hb', hlocal p b hpp]
    exact (norm_sub_le _ _).trans (by
      linarith [hb _ (pow_pos hpp.pos (b + 1)), hb _ (pow_pos hpp.pos b)])

theorem modelDivisorCoefficients : LongProductSpec.modelDivisorCoefficientsStatement := by
  intro R f hf q Q _ _ ξ τ h hQR
  obtain ⟨ha1, ham, hab⟩ := model_values R f ξ τ h hf
  refine divisorCoefficients R _ ha1 ham hab (fun p b hp hpR => ?_)
  apply model_rough_pow R f ξ τ h hf hp hpR
  intro hd
  exact (not_le_of_gt hpR) ((Nat.cast_le.mpr (Nat.le_of_dvd (NeZero.pos Q) hd)).trans hQR)

private def weightedSeries (r : ℂ) (z : ℕ → ℂ) : ℂ :=
  (1 - r) * ∑' b : ℕ, z b * r ^ b

private theorem series_summable {r : ℂ} (hr : ‖r‖ < 1)
    {z : ℕ → ℂ} {M : ℝ} (hz : ∀ b, ‖z b‖ ≤ M) :
    Summable (fun b => ‖z b * r ^ b‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun b => ?_)
    ((summable_geometric_of_lt_one (norm_nonneg r) hr).mul_left M)
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right (hz b) (by positivity)

private theorem weighted_succ {r : ℂ} (hr : ‖r‖ < 1)
    {z : ℕ → ℂ} {M : ℝ} (hz : ∀ b, ‖z b‖ ≤ M) :
    weightedSeries r z = (1 - r) * z 0 + r * weightedSeries r (fun b => z (b + 1)) := by
  have hs := (series_summable hr hz).of_norm
  have ht := (series_summable hr (fun b => hz (b + 1))).of_norm
  unfold weightedSeries
  conv_lhs => rw [hs.tsum_eq_zero_add]
  simp only [pow_zero, mul_one, pow_succ, ← mul_assoc, tsum_mul_right]
  ring

private theorem weighted_norm {x : ℝ} (hx : 0 ≤ x) (h₁ : x < 1)
    {z : ℕ → ℂ} (hz : ∀ b, ‖z b‖ ≤ 1) :
    ‖weightedSeries (x : ℂ) z‖ ≤ 1 := by
  have hr : ‖(x : ℂ)‖ < 1 := by simpa [abs_of_nonneg hx] using h₁
  have hgeom := hasSum_geometric_of_lt_one hx h₁
  have hbound : ‖∑' b : ℕ, z b * (x : ℂ) ^ b‖ ≤ (1 - x)⁻¹ := by
    refine (norm_tsum_le_tsum_norm (series_summable hr hz)).trans ?_
    rw [← hgeom.tsum_eq]
    apply (series_summable hr hz).tsum_le_tsum _ hgeom.summable
    intro b
    simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx]
    exact mul_le_of_le_one_left (by positivity) (hz b)
  unfold weightedSeries
  rw [norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_of_nonneg (by linarith : 0 ≤ 1 - x)]
  exact (mul_le_mul_of_nonneg_left hbound (by linarith : 0 ≤ 1 - x)).trans_eq
    (mul_inv_cancel₀ (by linarith))

private theorem weighted_close {x : ℝ} (hx : 0 ≤ x) (h₁ : x < 1)
    {z : ℕ → ℂ} (hz : ∀ b, ‖z b‖ ≤ 1) :
    ‖weightedSeries (x : ℂ) z - z 0‖ ≤ 2 * x := by
  have hr : ‖(x : ℂ)‖ < 1 := by simpa [abs_of_nonneg hx] using h₁
  rw [weighted_succ hr hz, show (1 - (x : ℂ)) * z 0 +
    (x : ℂ) * weightedSeries (x : ℂ) (fun b => z (b + 1)) - z 0 =
    (x : ℂ) * (weightedSeries (x : ℂ) (fun b => z (b + 1)) - z 0) by ring,
    norm_mul, Complex.norm_real, Real.norm_of_nonneg hx, mul_comm 2]
  exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
    (by linarith [weighted_norm hx h₁ (fun b => hz (b + 1)), hz 0])) hx

private theorem weighted_first_order {x : ℝ} (hx : 0 ≤ x) (h₁ : x < 1)
    {z : ℕ → ℂ} (hz : ∀ b, ‖z b‖ ≤ 1) (h0 : z 0 = 1) :
    ‖weightedSeries (x : ℂ) z - 1 - (z 1 - 1) * (x : ℂ)‖ ≤ 2 * x ^ 2 := by
  have hr : ‖(x : ℂ)‖ < 1 := by simpa [abs_of_nonneg hx] using h₁
  rw [weighted_succ hr hz, h0, show (1 - (x : ℂ)) * 1 +
    (x : ℂ) * weightedSeries (x : ℂ) (fun b => z (b + 1)) - 1 - (z 1 - 1) * (x : ℂ) =
    (x : ℂ) * (weightedSeries (x : ℂ) (fun b => z (b + 1)) - z 1) by ring,
    norm_mul, Complex.norm_real, Real.norm_of_nonneg hx]
  exact (mul_le_mul_of_nonneg_left (weighted_close hx h₁ (fun b => hz (b + 1))) hx).trans_eq
    (by ring)

private theorem log_approximation {E v : ℂ} {x : ℝ} (_hx : 0 ≤ x) (hx₃ : x ≤ 1 / 3)
    (hE : ‖E‖ ≤ 1) (hd : ‖E - 1‖ ≤ 2 * x)
    (he : ‖E - 1 - (v - 1) * (x : ℂ)‖ ≤ 2 * x ^ 2) :
    0 < ‖E‖ ∧ |Real.log ‖E‖ + (1 - v.re) * x| ≤ 20 * x ^ 2 := by
  have hRe := Complex.abs_re_le_norm (E - 1)
  have hIm := Complex.abs_im_le_norm (E - 1)
  have hre : 1 / 3 ≤ E.re := by
    simp only [Complex.sub_re, Complex.one_re] at hRe
    linarith [(abs_le.mp (hRe.trans hd)).1]
  have him : |E.im| ≤ 2 * x := by simpa using hIm.trans hd
  have hle := Complex.re_le_norm E
  have hN : 0 < ‖E‖ := by linarith
  have hsq : E.im ^ 2 ≤ (2 * x) ^ 2 := by
    rw [← sq_abs E.im]
    exact pow_le_pow_left₀ (abs_nonneg _) him _
  have hNR : ‖E‖ - E.re ≤ 6 * x ^ 2 := by
    have hh := mul_le_mul_of_nonneg_left (show 2 / 3 ≤ ‖E‖ + E.re by linarith)
      (sub_nonneg.mpr hle)
    nlinarith [Complex.sq_norm_sub_sq_re E]
  have hclose : 1 - ‖E‖ ≤ 2 * x := by
    simp only [Complex.sub_re, Complex.one_re] at hRe
    linarith [(abs_le.mp (hRe.trans hd)).1]
  have hlog₀ : ‖E‖ - 1 - 12 * x ^ 2 ≤ Real.log ‖E‖ := by
    have h₀ := Real.log_le_sub_one_of_pos (inv_pos.mpr hN)
    rw [Real.log_inv] at h₀
    have hi : ‖E‖⁻¹ ≤ 3 := by
      rw [inv_le_comm₀ hN (by norm_num : (0 : ℝ) < 3)]
      linarith
    have hsq' := pow_le_pow_left₀ (sub_nonneg.mpr hE) hclose 2
    have hmul := mul_le_mul_of_nonneg_left hi (sq_nonneg (1 - ‖E‖))
    have hid : (1 - ‖E‖) ^ 2 * ‖E‖⁻¹ = ‖E‖⁻¹ - 1 + (‖E‖ - 1) := by
      field_simp
      ring
    linarith
  have her := (Complex.abs_re_le_norm _).trans he
  simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero] at her
  refine ⟨hN, abs_le.mpr ⟨?_, ?_⟩⟩
  · linarith [(abs_le.mp her).1, sq_nonneg x]
  · linarith [(abs_le.mp her).2, Real.log_le_sub_one_of_pos hN, sq_nonneg x]

theorem oddFactor : LongProductSpec.oddFactorStatement := by
  refine ⟨20, by norm_num, ?_⟩
  intro R f hf q Q _ _ ξ τ h p hp hpR hp₃ hd
  let a := twistedModel R f ξ τ h
  let x : ℝ := (p : ℝ)⁻¹
  have hp₃' : (3 : ℝ) ≤ p := by exact_mod_cast hp₃
  have hx : 0 ≤ x := by positivity
  have hx₃ : x ≤ 1 / 3 := by
    simpa [x, one_div] using inv_anti₀ (show (0 : ℝ) < 3 by norm_num) hp₃'
  have hx₁ : x < 1 := by linarith
  obtain ⟨h1, _, ha⟩ := model_values R f ξ τ h hf
  have hz (b : ℕ) : ‖a (p ^ b)‖ ≤ 1 := ha _ (pow_pos hp.pos _)
  have heq : eulerFactor a p = weightedSeries (x : ℂ) (fun b => a (p ^ b)) := by
    simp [eulerFactor, LongProductSpec.eulerFactor, weightedSeries, x]
  have hfirst : a p = f p * conjugate (characterTwist ξ τ p) := by
    dsimp [a, twistedModel, LongProductSpec.twistedModel]
    have hg : modelSequence R f ξ τ p = f p :=
      (ModelData.small_prime_agreement R f ξ τ p hp hpR).2.1
    rw [hg, induced_at_prime ξ h hp hd, characterTwist, ← twist_conj τ p]
    simp only [conjugate, star_mul', mul_assoc]
  have h0 : (fun b => a (p ^ b)) 0 = 1 := by simpa using h1
  have hterm := log_approximation hx hx₃ (weighted_norm hx hx₁ hz)
    (by simpa only [h0] using weighted_close hx hx₁ hz)
    (by simpa only [pow_one] using weighted_first_order hx hx₁ hz h0)
  simpa only [← heq, hfirst, x, ← div_eq_mul_inv, inv_pow] using hterm

theorem levelFactor : LongProductSpec.levelFactorStatement := by
  intro R f q Q _ _ ξ τ h p hp hd
  let a := twistedModel R f ξ τ h
  have h0 : a (p ^ 0) = 1 := by
    simp [a, twistedModel, LongProductSpec.twistedModel, ModelData.model_one, characterSequence,
      conjugate, twist_one]
  have hz : characterSequence (DirichletCharacter.changeLevel h ξ) p = 0 := by
    have hc : ¬ IsCoprime (p : ℤ) (Q : ℤ) := by
      rw [Int.isCoprime_iff_nat_coprime]
      simpa using hp.coprime_iff_not_dvd.not.mpr (not_not_intro hd)
    simpa [characterSequence] using (Chars.induction h ξ (p : ℤ)).2.2 hc
  have hf (b : ℕ) : a (p ^ b) * ((p : ℂ)⁻¹) ^ b = if b = 0 then 1 else 0 := by
    by_cases hb : b = 0
    · subst b
      rw [h0]
      simp
    · simp [hb, a, twistedModel, LongProductSpec.twistedModel, char_pow, hz, conjugate]
  change (1 - (p : ℂ)⁻¹) * (∑' b : ℕ, a (p ^ b) * ((p : ℂ)⁻¹) ^ b) = _
  simp_rw [hf]
  simp

theorem twoFactor : LongProductSpec.twoFactorStatement := by
  intro R f hf hfc q _ ξ τ hR
  let a := twistedModel R f ξ τ (dvd_refl q)
  obtain ⟨ha1, _, ha⟩ := model_values R f ξ τ (dvd_refl q) hf
  have hpow (b : ℕ) : a (2 ^ b) = a 2 ^ b := by
    by_cases hb : b = 0
    · simp [hb, a, ha1]
    have hg (j : ℕ) (hj : 0 < j) : modelSequence R f ξ τ (2 ^ j) = f (2 ^ j) := by
      have ht : modelSequence R f ξ τ (2 ^ j) =
          if ((2 : ℕ) : ℝ) ≤ R then f (2 ^ j) else characterTwist ξ τ 2 ^ j :=
        ModelData.model_prime_pow R f ξ τ 2 j Nat.prime_two hj
      simpa [hR] using ht
    have hf2 : modelSequence R f ξ τ 2 = f 2 := by simpa using hg 1 Nat.one_pos
    have hfb (k : ℕ) : f (2 ^ (k + 1)) = f 2 ^ (k + 1) := by
      induction k with
      | zero => simp
      | succ k ih =>
        calc
          _ = f (2 ^ (k + 1)) * f 2 := by
            rw [pow_succ 2 (k + 1), hfc _ _ (by positivity) (by decide)]
          _ = f 2 ^ (k + 1 + 1) := by rw [ih, ← pow_succ]
    have hbval : f (2 ^ b) = f 2 ^ b := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb
      exact hfb k
    dsimp [a, twistedModel, LongProductSpec.twistedModel]
    rw [hg _ (Nat.pos_of_ne_zero hb), hf2, hbval, char_pow, twist_pow _ (by decide)]
    simp only [conjugate, star_pow, mul_pow]
  have hnorm : ‖a 2 / 2‖ ≤ 1 / 2 := by
    rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
    exact div_le_div_of_nonneg_right (ha 2 (by decide)) (by norm_num)
  have he : eulerFactor a 2 = (1 - (2 : ℂ)⁻¹) / (1 - a 2 / 2) := by
    change (1 - ((2 : ℕ) : ℂ)⁻¹) * (∑' b : ℕ, a (2 ^ b) * (((2 : ℕ) : ℂ)⁻¹) ^ b) = _
    simp_rw [Nat.cast_ofNat, hpow, ← mul_pow, ← div_eq_mul_inv]
    rw [tsum_geometric_of_norm_lt_one (hnorm.trans_lt (by norm_num))]
    rfl
  change eulerFactor a 2 = _ ∧ _
  refine ⟨he, ?_⟩
  have hd : 0 < ‖1 - a 2 / 2‖ := by
    rw [norm_pos_iff, sub_ne_zero]
    intro heq
    rw [← heq, norm_one] at hnorm
    norm_num at hnorm
  change 1 / 3 ≤ ‖eulerFactor a 2‖
  rw [he, norm_div, show ‖1 - (2 : ℂ)⁻¹‖ = 1 / 2 by
    rw [show (1 : ℂ) - 2⁻¹ = (↑(1 / 2 : ℝ) : ℂ) by norm_num]
    simp]
  apply (le_div_iff₀ hd).mpr
  have ht := (norm_sub_le (1 : ℂ) (a 2 / 2)).trans (add_le_add_right hnorm _)
  rw [norm_one] at ht
  linarith

open private cutoff_ge_two loglog_tendsto rounding_absorbed smooth_eq_factored from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Tail

private theorem level_le {f : ArithmeticSequence} {q Q B : ℕ} [NeZero q]
    (hq : q ≤ B) (h : admissibleLevel f q Q) : Q ≤ 2 * B := by
  rcases h with rfl | ⟨rfl, _⟩
  · exact (Nat.lcm_le_mul (by decide : 0 < (2 : ℕ)) (NeZero.pos q)).trans (Nat.mul_le_mul_left _ hq)
  · omega

private theorem cutoff_eventually_le_X : ∀ᶠ X : ℝ in atTop, modelCutoff X ≤ X := by
  filter_upwards [rounding_absorbed 1 one_pos, loglog_tendsto.eventually_ge_atTop 1,
    Real.tendsto_log_atTop.eventually_ge_atTop 1, eventually_ge_atTop (0 : ℝ)]
    with X hd hl hL hX
  have hRD : modelCutoff X ≤ modelDivisorCutoff X := by
    apply Real.exp_le_exp.mpr
    exact pow_le_pow_right₀ hl (by decide)
  have hlow : modelLower X ≤ X := by
    apply mul_le_of_le_one_right hX
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (pow_nonneg (by linarith) _))
  have hpow : modelLog X ^ (-(1 : ℝ)) ≤ 1 := by
    rw [Real.rpow_neg_one]
    exact inv_le_one_of_one_le₀ hL
  exact hRD.trans (hd.trans ((mul_le_of_le_one_right (by unfold modelLower; positivity) hpow).trans hlow))

theorem productLower : LongProductSpec.productLowerStatement := by
  obtain ⟨C, hC, hodd⟩ := oddFactor
  let S : ℝ := ∑' p : ℕ, 1 / (p : ℝ) ^ 2
  have hs : Summable (fun p : ℕ => 1 / (p : ℝ) ^ 2) := by
    exact (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2 : ℕ)))
  intro B D
  let K : ℝ := D + C * S + 2 * (2 * B + 2)
  refine ⟨Real.exp (-K), Real.exp_pos _, ?_⟩
  filter_upwards [cutoff_ge_two, cutoff_eventually_le_X] with X htwo hRX
  intro f hf _ q Q _ _ ξ _ τ h hq hQ hD
  let R := modelCutoff X
  let a := twistedModel R f ξ τ h
  let P := primesUpTo R
  let δ (p : ℕ) : ℝ := (1 - (f p * conjugate (characterTwist ξ τ p)).re) / (p : ℝ)
  have hδ (p : ℕ) (hp : p.Prime) : 0 ≤ δ p := by
    apply div_nonneg _ (by positivity)
    apply sub_nonneg.mpr
    refine (Complex.re_le_norm _).trans ?_
    simp only [norm_mul, conjugate, norm_star, characterTwist, twist_norm, mul_one]
    exact (mul_le_of_le_one_right (norm_nonneg _) (ξ.norm_le_one _)).trans (hf _ hp.pos)
  have hpE (p : ℕ) (hp : p ∈ P) :
      0 < ‖eulerFactor a p‖ ∧
      -(δ p + C * (1 / (p : ℝ) ^ 2) + (if p ≤ 2 * B + 2 then 2 else 0)) ≤
        Real.log ‖eulerFactor a p‖ := by
    obtain ⟨hpp, hpR⟩ := (mem_primesUpTo _ _).mp hp
    have hbnd (hb : (1 : ℝ) / 3 ≤ ‖eulerFactor a p‖) (hm : p ≤ 2 * B + 2) :
        0 < ‖eulerFactor a p‖ ∧
          -(δ p + C * (1 / (p : ℝ) ^ 2) + (if p ≤ 2 * B + 2 then 2 else 0)) ≤
            Real.log ‖eulerFactor a p‖ := by
      have hpos : 0 < ‖eulerFactor a p‖ := by linarith
      have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
      rw [Real.log_inv] at hlog
      have hi : ‖eulerFactor a p‖⁻¹ ≤ 3 := by
        rw [inv_le_comm₀ hpos (by norm_num : (0 : ℝ) < 3)]
        norm_num
        exact hb
      rw [ite_eq_left hm]
      exact ⟨hpos, by linarith [hδ p hpp, show 0 ≤ C * (1 / (p : ℝ) ^ 2) by positivity]⟩
    by_cases hd : p ∣ Q
    · apply hbnd
      · have he : eulerFactor a p = 1 - (p : ℂ)⁻¹ := levelFactor R f ξ τ h p hpp hd
        rw [he, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_one,
          ← Complex.ofReal_sub, Complex.norm_real]
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
        have hi : (p : ℝ)⁻¹ ≤ 1 / 2 := by
          simpa [one_div] using inv_anti₀ (show (0 : ℝ) < 2 by norm_num) hp2
        exact (by linarith : (1 : ℝ) / 3 ≤ 1 - (p : ℝ)⁻¹).trans (le_abs_self _)
      · exact (Nat.le_of_dvd (NeZero.pos Q) hd).trans (by have := level_le hq hQ; omega)
    · by_cases hp2 : p = 2
      · subst p
        rcases hQ with hQ | ⟨rfl, hfc⟩
        · exact (hd (hQ ▸ Nat.dvd_lcm_left 2 q)).elim
        · exact hbnd (twoFactor R f hf hfc ξ τ htwo).2 (by omega)
      · have hp3 : 3 ≤ p := by have := hpp.two_le; omega
        obtain ⟨hn, hl⟩ := hodd R f hf ξ τ h p hpp hpR hp3 hd
        refine ⟨hn, ?_⟩
        have hl' := (abs_le.mp hl).1
        change -(C / (p : ℝ) ^ 2) ≤ Real.log ‖eulerFactor a p‖ + δ p at hl'
        rw [div_eq_mul_one_div] at hl'
        have hi : 0 ≤ (if p ≤ 2 * B + 2 then (2 : ℝ) else 0) := by split <;> norm_num
        linarith
  have hsumδ : ∑ p ∈ P, δ p ≤ D := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg (t := primesUpTo X) ?_ (fun p hp _ =>
      hδ p ((mem_primesUpTo _ _).mp hp).1)).trans hD
    intro p hp
    obtain ⟨hpp, hpR⟩ := (mem_primesUpTo _ _).mp hp
    exact (mem_primesUpTo _ _).mpr ⟨hpp, hpR.trans hRX⟩
  have hsumS : ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2 ≤ S :=
    hs.sum_le_tsum _ (fun _ _ => by positivity)
  have hsumI : (∑ p ∈ P, if p ≤ 2 * B + 2 then (2 : ℝ) else 0) ≤ 2 * (2 * B + 2) := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have hc : #(P.filter fun p => p ≤ 2 * B + 2) ≤ 2 * B + 2 := by
      apply (card_le_card (t := Ioc 0 (2 * B + 2)) ?_).trans (by simp)
      intro p hp
      obtain ⟨hp, hle⟩ := mem_filter.mp hp
      exact mem_Ioc.mpr ⟨((mem_primesUpTo _ _).mp hp).1.pos, hle⟩
    have hc' : (#(P.filter fun p => p ≤ 2 * B + 2) : ℝ) ≤ 2 * (B : ℝ) + 2 := by
      exact_mod_cast hc
    linarith
  rw [norm_prod, ← Real.exp_log (Finset.prod_pos (fun p hp => (hpE p hp).1)), Real.exp_le_exp,
    Real.log_prod (fun p hp => (hpE p hp).1.ne')]
  have hh := Finset.sum_le_sum (s := P) (fun p hp => (hpE p hp).2)
  rw [sum_neg_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum] at hh
  dsimp [K]
  linarith [mul_le_mul_of_nonneg_left hsumS hC.le]

private theorem coefficient_le_nat (d : ℕ) (hd : 0 < d) :
    (2 : ℝ) ^ d.primeFactors.card ≤ d := by
  calc
    _ = ∏ p ∈ d.primeFactors, (2 : ℝ) := by rw [prod_const]
    _ ≤ ∏ p ∈ d.primeFactors, (p : ℝ) ^ d.factorization p := by
      apply prod_le_prod₀ (fun _ _ => by positivity)
      intro p hp
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      have hb : 1 ≤ d.factorization p := Nat.pos_of_ne_zero
        (Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization]))
      exact hp2.trans (by simpa using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ p) hb)
    _ = d := by
      exact_mod_cast ((Nat.prod_factorization_eq_prod_primeFactors
        (n := d) (fun p b => p ^ b)).symm.trans (Nat.prod_factorization_pow_eq_self hd.ne'))

private theorem weighted_euler_product {R : ℝ} {a u : ArithmeticSequence}
    (ha : OneBounded a) (ha1 : a 1 = 1) (hu1 : u 1 = 1)
    (hum : CoprimeMultiplicative u) (hu0 : ∀ n, n ∉ smoothNumbers R → u n = 0)
    (hloc : ∀ p b, Nat.Prime p → u (p ^ (b + 1)) = a (p ^ (b + 1)) - a (p ^ b)) :
    Summable (fun d : ℕ => ‖u d * (d : ℂ)⁻¹‖) ∧
      (∑' d : ℕ, u d * (d : ℂ)⁻¹) = ∏ p ∈ primesUpTo R, eulerFactor a p := by
  let w (d : ℕ) := u d * (d : ℂ)⁻¹
  have hw1 : w 1 = 1 := by simp [w, hu1]
  have hw0 : w 0 = 0 := by simp [w]
  have hwm {m n : ℕ} (hmn : Nat.Coprime m n) : w (m * n) = w m * w n := by
    by_cases hm : m = 0
    · simp [hm, hw0]
    by_cases hn : n = 0
    · simp [hn, hw0]
    dsimp [w]
    rw [hum m n (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hn) hmn, Nat.cast_mul, mul_inv]
    ring
  have hlocs {p : ℕ} (hp : p.Prime) : Summable (fun b : ℕ => ‖w (p ^ b)‖) := by
    have hp' : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    have hr : ‖(p : ℂ)⁻¹‖ < 1 := by
      rw [norm_inv, Complex.norm_natCast]
      exact inv_lt_one_of_one_lt₀ hp'
    have hu (b : ℕ) : ‖u (p ^ b)‖ ≤ 2 := by
      cases b with
      | zero => norm_num [hu1]
      | succ b =>
        rw [hloc p b hp]
        exact (norm_sub_le _ _).trans (by
          linarith [ha _ (pow_pos hp.pos (b + 1)), ha _ (pow_pos hp.pos b)])
    simpa only [w, Nat.cast_pow, inv_pow] using series_summable hr hu
  have hfactor {p : ℕ} (hp : p.Prime) : (∑' b : ℕ, w (p ^ b)) = eulerFactor a p := by
    let r : ℂ := (p : ℂ)⁻¹
    let z (b : ℕ) := a (p ^ b)
    have hp' : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    have hr : ‖r‖ < 1 := by
      rw [show r = (p : ℂ)⁻¹ from rfl, norm_inv, Complex.norm_natCast]
      exact inv_lt_one_of_one_lt₀ hp'
    have hz (b : ℕ) : ‖z b‖ ≤ 1 := ha _ (pow_pos hp.pos _)
    have hs := (series_summable hr hz).of_norm
    have ht := (series_summable hr (fun b => hz (b + 1))).of_norm
    have hzero : z 0 = 1 := by simp [z, ha1]
    change (∑' b : ℕ, w (p ^ b)) = weightedSeries r z
    rw [(hlocs hp).of_norm.tsum_eq_zero_add, pow_zero, hw1]
    have he (b : ℕ) : w (p ^ (b + 1)) =
        z (b + 1) * r ^ (b + 1) - (z b * r ^ b) * r := by
      dsimp [w, z, r]
      rw [hloc p b hp, Nat.cast_pow, ← inv_pow, pow_succ]
      ring
    simp_rw [he, pow_succ r, ← mul_assoc]
    rw [Summable.tsum_sub (ht.mul_right r) (hs.mul_right r), tsum_mul_right, tsum_mul_right]
    unfold weightedSeries
    conv_rhs => rw [hs.tsum_eq_zero_add]
    simp only [hzero, pow_zero, mul_one, pow_succ, ← mul_assoc, tsum_mul_right]
    conv_lhs => enter [2, 2, 1]; rw [hs.tsum_eq_zero_add]
    simp only [hzero, pow_zero, mul_one, pow_succ, ← mul_assoc, tsum_mul_right]
    ring
  have hprod := EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum
    hw1 (@hwm) (@hlocs) (primesUpTo R)
  rw [filter_true_of_mem (fun p hp => ((mem_primesUpTo _ _).mp hp).1), ← smooth_eq_factored] at hprod
  have hsum := (hasSum_subtype_iff_indicator (s := smoothNumbers R) (f := w)).mp hprod.2
  have he : (smoothNumbers R).indicator w = w := by
    ext d
    by_cases hd : d ∈ smoothNumbers R
    · simp [hd]
    · simp [hd, w, hu0 d hd]
  rw [he] at hsum
  have hnorm := (hasSum_subtype_iff_indicator (s := smoothNumbers R) (f := fun d => ‖w d‖)).mp
    hprod.1.hasSum
  have he' : (smoothNumbers R).indicator (fun d => ‖w d‖) = fun d => ‖w d‖ := by
    ext d
    by_cases hd : d ∈ smoothNumbers R
    · simp [hd]
    · simp [hd, w, hu0 d hd]
  rw [he'] at hnorm
  refine ⟨hnorm.summable, hsum.tsum_eq.trans ?_⟩
  exact Finset.prod_congr rfl (fun p hp => hfactor ((mem_primesUpTo _ _).mp hp).1)

private theorem sum_prefix_eq {a u : ArithmeticSequence}
    (ha : ∀ n, 0 < n → a n = ∑ d ∈ n.divisors, u d) (Z : ℝ) :
    (∑ n ∈ Ioc 0 ⌊Z⌋₊, a n) =
      ∑ d ∈ Ioc 0 ⌊Z⌋₊, u d * (⌊Z / (d : ℝ)⌋₊ : ℂ) := by
  rw [sum_congr rfl (fun n hn => ha n (mem_Ioc.mp hn).1)]
  calc
    _ = ∑ n ∈ Ioc 0 ⌊Z⌋₊, ∑ d ∈ Ioc 0 ⌊Z⌋₊, if d ∣ n then u d else 0 := by
      apply sum_congr rfl
      intro n hn
      rw [← sum_filter]
      congr 1
      ext d
      have hn' := mem_Ioc.mp hn
      simp only [Nat.mem_divisors, mem_filter, mem_Ioc]
      exact ⟨fun ⟨h, _⟩ => ⟨⟨Nat.pos_of_dvd_of_pos h hn'.1,
        (Nat.le_of_dvd hn'.1 h).trans hn'.2⟩, h⟩, fun h => ⟨h.2, hn'.1.ne'⟩⟩
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro d _
      rw [← sum_filter, sum_const, nsmul_eq_mul, Nat.Ioc_filter_dvd_card_eq_div,
        Nat.floor_div_natCast, mul_comm]


private theorem prefix_error {a u : ArithmeticSequence} (X Z : ℝ) (hZ : 0 ≤ Z)
    (hu0 : ∀ n, n ∉ smoothNumbers (modelCutoff X) → u n = 0)
    (hub : ∀ n, ‖u n‖ ≤ (2 : ℝ) ^ n.primeFactors.card)
    (hconv : ∀ n, 0 < n → a n = ∑ d ∈ n.divisors, u d)
    (hsu : Summable (fun d : ℕ => ‖u d * (d : ℂ)⁻¹‖))
    (hst : Summable (TailSpec.smoothTailTerm X)) :
    ‖(∑ n ∈ Ioc 0 ⌊Z⌋₊, a n) - (Z : ℂ) * (∑' d : ℕ, u d * (d : ℂ)⁻¹)‖ ≤
      modelDivisorCutoff X ^ 2 + Z * (∑' d, TailSpec.smoothTailTerm X d) := by
  let D := modelDivisorCutoff X
  let s := Ioc 0 ⌊D⌋₊
  let F (d : ℕ) : ℂ := u d * (⌊Z / (d : ℝ)⌋₊ : ℂ)
  let G (d : ℕ) : ℂ := (Z : ℂ) * (u d * (d : ℂ)⁻¹)
  let W (d : ℕ) : ℝ := (if d ∈ s then D else 0) + Z * TailSpec.smoothTailTerm X d
  have hD : 0 ≤ D := (Real.exp_pos _).le
  have hfin (d : ℕ) (hd : d ∉ Ioc 0 ⌊Z⌋₊) : F d = 0 := by
    by_cases hd0 : d = 0
    · simp [hd0, F]
    have hdz : ⌊Z⌋₊ < d := by simpa [mem_Ioc, Nat.pos_of_ne_zero hd0] using hd
    have hlt : Z < (d : ℝ) := (Nat.floor_lt hZ).mp hdz
    have hd' : 0 < (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hd0
    have hz : Z / (d : ℝ) < 1 := (div_lt_one hd').mpr hlt
    simp [F, Nat.floor_eq_zero.mpr hz]
  have hF : Summable F := summable_of_ne_finset_zero hfin
  have hFn : Summable (fun d => ‖F d‖) :=
    summable_of_ne_finset_zero (fun d hd => by rw [hfin d hd, norm_zero])
  have hGn : Summable (fun d => ‖G d‖) := by
    simpa only [G, norm_mul, ← mul_assoc] using hsu.mul_left ‖(Z : ℂ)‖
  have hW : Summable W :=
    (summable_of_ne_finset_zero (s := s) (fun d hd => ite_eq_right hd)).add (hst.mul_left Z)
  have hWle (d : ℕ) : ‖F d - G d‖ ≤ W d := by
    by_cases hd : d ∈ smoothNumbers (modelCutoff X)
    · have hdpos : 0 < d := hd.1
      have hdreal : 0 < (d : ℝ) := Nat.cast_pos.mpr hdpos
      have hz : 0 ≤ Z / (d : ℝ) := div_nonneg hZ hdreal.le
      have hfloor := Nat.floor_le hz
      have hgap := Nat.lt_floor_add_one (Z / (d : ℝ))
      have hnorm : ‖F d - G d‖ =
          ‖u d‖ * (Z / (d : ℝ) - (⌊Z / (d : ℝ)⌋₊ : ℝ)) := by
        dsimp [F, G]
        rw [show (Z : ℂ) * (u d * (d : ℂ)⁻¹) = u d * ((Z / (d : ℝ) : ℝ) : ℂ) by
          push_cast
          rw [div_eq_mul_inv]
          ring, ← mul_sub, norm_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_sub,
          Complex.norm_real, Real.norm_of_nonpos (sub_nonpos.mpr hfloor), neg_sub]
      rw [hnorm]
      by_cases hdD : (d : ℝ) ≤ D
      · have hds : d ∈ s := mem_Ioc.mpr ⟨hdpos, (Nat.le_floor_iff hD).mpr hdD⟩
        have hdu := ((hub d).trans (coefficient_le_nat d hdpos)).trans hdD
        have hh := mul_le_mul_of_nonneg_left (show Z / (d : ℝ) - ↑⌊Z / (d : ℝ)⌋₊ ≤ 1 by
          linarith) (norm_nonneg (u d))
        have htail : TailSpec.smoothTailTerm X d = 0 := by
          unfold TailSpec.smoothTailTerm
          rw [ite_eq_right (fun h => (not_lt_of_ge hdD) h.2)]
        simpa [W, hds, htail] using hh.trans (by simpa using hdu)
      · have hds : d ∉ s := fun hh => hdD ((Nat.le_floor_iff hD).mp (mem_Ioc.mp hh).2)
        have hv : Z / (d : ℝ) - ↑⌊Z / (d : ℝ)⌋₊ ≤ Z / (d : ℝ) :=
          sub_le_self _ (Nat.cast_nonneg _)
        have htail : TailSpec.smoothTailTerm X d = (2 : ℝ) ^ d.primeFactors.card / d := by
          unfold TailSpec.smoothTailTerm
          rw [ite_eq_left (And.intro hd (lt_of_not_ge hdD))]
        simp only [W, hds, ite_false, zero_add, htail]
        calc
          _ ≤ ‖u d‖ * (Z / (d : ℝ)) := mul_le_mul_of_nonneg_left hv (norm_nonneg _)
          _ ≤ (2 : ℝ) ^ d.primeFactors.card * (Z / (d : ℝ)) :=
            mul_le_mul_of_nonneg_right (hub _) hz
          _ = _ := by ring
    · simp [F, G, hu0 d hd, W, TailSpec.smoothTailTerm, hd]
      split <;> positivity
  have hs' : (∑' d : ℕ, if d ∈ s then D else 0) ≤ D ^ 2 := by
    rw [tsum_eq_sum (s := s) (fun d hd => ite_eq_right hd), sum_congr rfl (fun d hd => ite_eq_left hd),
      sum_const, nsmul_eq_mul, pow_two]
    have hc : (#s : ℝ) ≤ D := by
      simpa [s, Nat.card_Ioc] using Nat.floor_le hD
    exact mul_le_mul_of_nonneg_right hc hD
  have hEqF : (∑' d, F d) = ∑ n ∈ Ioc 0 ⌊Z⌋₊, a n := by
    rw [tsum_eq_sum hfin, sum_prefix_eq hconv Z]
  have hEqG : (∑' d, G d) = (Z : ℂ) * (∑' d : ℕ, u d * (d : ℂ)⁻¹) :=
    tsum_mul_left
  rw [← hEqF, ← hEqG, ← hF.tsum_sub hGn.of_norm]
  refine (norm_tsum_le_tsum_norm ((hFn.add hGn).of_nonneg_of_le
    (fun _ => norm_nonneg _) (fun d => norm_sub_le (F d) (G d)))).trans ?_
  have herr := Summable.of_nonneg_of_le (fun d => norm_nonneg (F d - G d)) hWle hW
  refine (herr.tsum_le_tsum hWle hW).trans ?_
  rw [show (∑' d, W d) = (∑' d : ℕ, if d ∈ s then D else 0) + Z * ∑' d, TailSpec.smoothTailTerm X d by
    rw [← tsum_mul_left]
    exact Summable.tsum_add (summable_of_ne_finset_zero (s := s) (fun d hd => ite_eq_right hd))
      (hst.mul_left Z)]
  gcongr

private theorem dyadic_error {a u : ArithmeticSequence} (X : ℝ) (hX : 0 < X)
    (hu0 : ∀ n, n ∉ smoothNumbers (modelCutoff X) → u n = 0)
    (hub : ∀ n, ‖u n‖ ≤ (2 : ℝ) ^ n.primeFactors.card)
    (hconv : ∀ n, 0 < n → a n = ∑ d ∈ n.divisors, u d)
    (hsu : Summable (fun d : ℕ => ‖u d * (d : ℂ)⁻¹‖))
    (hst : Summable (TailSpec.smoothTailTerm X)) :
    ‖dyadicMean a X - (∑' d : ℕ, u d * (d : ℂ)⁻¹)‖ ≤
      2 * (modelDivisorCutoff X ^ 2 / X) + 3 * (∑' d, TailSpec.smoothTailTerm X d) := by
  let P (Z : ℝ) : ℂ := ∑ n ∈ Ioc 0 ⌊Z⌋₊, a n
  let U := ∑' d : ℕ, u d * (d : ℂ)⁻¹
  have he : (∑ n ∈ Ioc ⌊X⌋₊ ⌊2 * X⌋₊, a n) = P (2 * X) - P X := by
    have hfloor : ⌊X⌋₊ ≤ ⌊2 * X⌋₊ := Nat.floor_le_floor (by linarith)
    have hu : Ioc 0 ⌊X⌋₊ ∪ Ioc ⌊X⌋₊ ⌊2 * X⌋₊ = Ioc 0 ⌊2 * X⌋₊ := by
      ext n
      simp only [mem_union, mem_Ioc]
      omega
    have hd : Disjoint (Ioc 0 ⌊X⌋₊) (Ioc ⌊X⌋₊ ⌊2 * X⌋₊) := by
      simp only [disjoint_left, mem_Ioc]
      omega
    have hh := sum_union (f := a) hd
    rw [hu] at hh
    dsimp [P]
    linear_combination -hh
  change ‖(∑ n ∈ Ioc ⌊X⌋₊ ⌊2 * X⌋₊, a n) / (X : ℂ) - U‖ ≤ _
  have hXc : (X : ℂ) ≠ 0 := by exact_mod_cast hX.ne'
  rw [he, show (P (2 * X) - P X) / (X : ℂ) - U =
    ((P (2 * X) - ((2 * X : ℝ) : ℂ) * U) - (P X - (X : ℂ) * U)) / (X : ℂ) by
      push_cast
      field_simp
      ring,
    norm_div, Complex.norm_real, Real.norm_of_nonneg hX.le]
  have h₁ := prefix_error X X hX.le hu0 hub hconv hsu hst
  have h₂ := prefix_error X (2 * X) (by positivity) hu0 hub hconv hsu hst
  apply (div_le_iff₀ hX).mpr
  apply (norm_sub_le _ _).trans
  calc
    _ ≤ _ := add_le_add h₂ h₁
    _ = _ := by field_simp; ring

private theorem divisor_rounding_vanishes :
    Tendsto (fun X : ℝ => modelDivisorCutoff X ^ 2 / X) atTop (𝓝 0) := by
  have hh : Tendsto (fun X : ℝ => Real.exp (-(1 / 2 : ℝ) * Real.log X)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (Real.tendsto_log_atTop.const_mul_atTop_of_neg (by norm_num))
  apply squeeze_zero' _ _ hh
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with X hX using by positivity
  · have hlo := (Real.isLittleO_pow_log_id_atTop (n := 4)).def (show (0 : ℝ) < 1 / 4 by norm_num)
    filter_upwards [Real.tendsto_log_atTop.eventually hlo,
      Real.tendsto_log_atTop.eventually_ge_atTop 0, eventually_gt_atTop (0 : ℝ)] with X h hL hX
    change ‖modelLogLog X ^ 4‖ ≤ (1 / 4 : ℝ) * ‖Real.log X‖ at h
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hL] at h
    calc
      _ = Real.exp (2 * modelLogLog X ^ 4 - Real.log X) := by
        rw [Real.exp_sub, Real.exp_log hX, modelDivisorCutoff, ← Real.exp_nat_mul]
        norm_num
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

theorem modelMean : LongProductSpec.modelMeanStatement := by
  intro B ε hε
  obtain ⟨C, hC, htail⟩ := Tail.smooth_tail 1 one_pos
  have ht : Tendsto (fun X : ℝ => C / Real.log X) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have hsum : Tendsto (fun X : ℝ => 2 * (modelDivisorCutoff X ^ 2 / X) +
      3 * (C / Real.log X)) atTop (𝓝 0) := by
    simpa using (divisor_rounding_vanishes.const_mul 2).add (ht.const_mul 3)
  have hR : ∀ᶠ X : ℝ in atTop, ((2 * B : ℕ) : ℝ) ≤ modelCutoff X := by
    filter_upwards [ModelData.cutoff_eventually_gt 1,
      Real.tendsto_log_atTop.eventually_ge_atTop ((2 * B : ℕ) : ℝ)] with X hR hB
    exact hB.trans (by simpa [modelLog] using hR.le)
  filter_upwards [hR, htail, hsum.eventually (eventually_le_nhds hε),
    eventually_gt_atTop (0 : ℝ)] with X hRX ht hsmall hX
  intro f hf _ q Q _ _ ξ _ τ h hq hQ
  let R := modelCutoff X
  let a := twistedModel R f ξ τ h
  obtain ⟨ha1, _, hab⟩ := model_values R f ξ τ h hf
  have hQR : (Q : ℝ) ≤ R := (Nat.cast_le.mpr (level_le hq hQ)).trans hRX
  obtain ⟨u, hu1, hum, hu0, hub, hloc, hconv⟩ :=
    modelDivisorCoefficients R f hf ξ τ h hQR
  obtain ⟨hsu, he⟩ := weighted_euler_product hab ha1 hu1 hum hu0 hloc
  have hh := dyadic_error X hX hu0 hub hconv hsu ht.1
  rw [he] at hh
  refine hh.trans ?_
  have ht' : (∑' d, TailSpec.smoothTailTerm X d) ≤ C / Real.log X := by
    simpa [modelLog, Real.rpow_neg_one, div_eq_mul_inv] using ht.2
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left ht' (by norm_num : (0 : ℝ) ≤ 3))).trans hsmall

end
end LocalUniformity.LongProduct
