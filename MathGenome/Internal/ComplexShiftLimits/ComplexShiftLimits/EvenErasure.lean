import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.EvenErasure
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MaskOrder
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Quotient

open scoped BigOperators

namespace ComplexShiftLimits.EvenErasure

open EvenErasureSpec TopCoordinatesSpec CosetTestSpec
open Polynomial

noncomputable section

abbrev witness := EvenErasureSpec.witness

private theorem witnessAngle_top (k : ℕ) :
    (witnessAngle k).natDegree ≤ k ∧
    (k.factorial : ℝ) * (witnessAngle k).coeff k = 2 * Real.pi / (2 : ℝ)^k := by
  let A : ℝ[X] := C (1 / 2 : ℝ) * X - C (1 / 2 : ℝ)
  have hA : A.natDegree = 1 := by
    dsimp [A]
    rw [natDegree_sub_C, natDegree_C_mul_X _ (by norm_num)]
  have hAc : A.leadingCoeff = 1 / 2 := by
    rw [← coeff_natDegree, hA]
    norm_num [A, coeff_sub, coeff_C_mul_X, coeff_C]
  have hdeg : ((descPochhammer ℝ k).comp A).natDegree = k := by
    rw [natDegree_comp, descPochhammer_natDegree, hA, mul_one]
  refine ⟨(natDegree_C_mul_le _ _).trans hdeg.le, ?_⟩
  change (k.factorial : ℝ) * (C (2 * Real.pi / (k.factorial : ℝ)) *
    (descPochhammer ℝ k).comp A).coeff k = _
  have hcoeff : ((descPochhammer ℝ k).comp A).coeff k =
      ((descPochhammer ℝ k).comp A).leadingCoeff := by
    exact (congrArg ((descPochhammer ℝ k).comp A).coeff hdeg).symm.trans coeff_natDegree
  rw [coeff_C_mul, hcoeff, leadingCoeff_comp (by rw [hA]; decide), hAc]
  rw [show (descPochhammer ℝ k).leadingCoeff = 1 from (monic_descPochhammer ℝ k).leadingCoeff,
    one_mul, descPochhammer_natDegree]
  have hf : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  rw [one_div, inv_pow, div_eq_mul_inv (2 * Real.pi) ((2 : ℝ)^k)]
  field_simp

private theorem witness_on_odd (k : ℕ) (n : ℤ) (hn : Odd n) : witness k n = 1 := by
  obtain ⟨j, hj⟩ := hn
  have harg : (1 / 2 : ℝ) * (n : ℝ) - 1 / 2 = (j : ℝ) := by
    rw [hj]
    push_cast
    ring
  unfold witness EvenErasureSpec.witness witnessAngle
  simp only [eval_mul, eval_C, eval_comp, eval_sub, eval_X, harg]
  rw [← descPochhammer_eval_cast]
  have hf : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  rw [← signedBinomialFactorial, Int.cast_mul, Int.cast_natCast]
  convert Circle.exp_two_pi_mul_int (signedBinomial j k) using 2
  field_simp

theorem witnessProperties : witnessStatement := by
  intro k _
  obtain ⟨hk, hc⟩ := witnessAngle_top k
  have h := realPolynomialPhase k (witnessAngle k) hk
  have ht : leadingDifference k (witness k) = Circle.exp (2 * Real.pi / (2 : ℝ)^k) :=
    h.2.2.trans (congrArg Circle.exp hc)
  refine ⟨h.2.1, witness_on_odd k, ht, ?_⟩
  change IsPrimitiveRoot (leadingDifference k (witness k)) (2^k)
  rw [ht]
  apply IsPrimitiveRoot.of_map_of_injective (f := Circle.coeHom) _ Subtype.coe_injective
  change IsPrimitiveRoot (↑(Circle.exp (2 * Real.pi / (2 : ℝ)^k)) : ℂ) (2^k)
  convert Complex.isPrimitiveRoot_exp (2^k) (pow_ne_zero _ (by decide)) using 1
  rw [Circle.coe_exp]
  congr 1
  push_cast
  ring

private theorem prime_not_dvd_conductor {χ : ResidueSpec.ModelCharacter} (hχ : χ.level = 1)
    (p : Nat.Primes) : ¬ p.val ∣ (χ.level : ℕ) := by
  simpa [hχ] using p.prop.not_dvd_one

set_option backward.isDefEq.respectTransparency false in
private theorem comparisonModulus_eq_two (k : ℕ) (χ : ResidueSpec.ModelCharacter)
    (hχ : χ.level = 1) : (comparisonModulus evenMask k χ χ : ℕ) = 2 := by
  classical
  have hP : LiveModulusSpec.liveModulusPrimes evenMask k (χ.level.lcm χ.level) =
      {⟨2, Nat.prime_two⟩} := by
    have htwo : (2 : ℕ) ≤ k + 2 := by omega
    ext p
    rw [memLiveModulusPrimes]
    constructor
    · exact fun hp => Finset.mem_singleton.mpr hp.1
    · intro hp
      have hp' : p = (⟨2, Nat.prime_two⟩ : Nat.Primes) := Finset.mem_singleton.mp hp
      exact ⟨hp', Or.inr (hp'.symm ▸ htwo)⟩
  change (∏ p ∈ LiveModulusSpec.liveModulusPrimes evenMask k (χ.level.lcm χ.level),
    p.val ^ max 1 ((χ.level.lcm χ.level : ℕ+).val.factorization p.val)) = 2
  rw [hP, Finset.prod_singleton]
  simp [hχ, PNat.lcm_coe]

open private pureMaskRatio from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MaskInterpolation in
theorem witnessPasses : witnessPassesStatement := by
  intro k χ w hk hχ
  refine ⟨?_, (witnessProperties k hk).1, ?_⟩
  · intro p hp
    exact (ZMod.castHom hp _).map_zero
  · intro n hn
    change witness k n = comparisonRatio evenMask k χ χ w w 0 n
    rw [pureMaskRatio evenMask k χ w (fun p _ => prime_not_dvd_conductor hχ p)]
    apply witness_on_odd
    have hn' : IsUnit (n : ZMod 2) := by
      rwa [comparisonModulus_eq_two k χ hχ] at hn
    exact (Int.even_or_odd n).resolve_left fun he => hn'.ne_zero he.intCast_zmod_two

private theorem two_mask_exponent (k : ℕ) :
    MaskOrderSpec.maskPrimeExponent ⟨2, Nat.prime_two⟩ k = k := by
  have hs (m : ℕ) :
      ∑ j ∈ Finset.range m, (k / 2^j - k / 2^(j+1)) = k - k / 2^m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      have h₁ : k / 2^m ≤ k := Nat.div_le_self _ _
      have h₂ : k / 2^(m+1) ≤ k / 2^m :=
        Nat.div_le_div_left (Nat.pow_le_pow_right (by decide) (Nat.le_succ m)) (by positivity)
      omega
  unfold MaskOrderSpec.maskPrimeExponent
  simp only [show (2 : ℕ) - 1 = 1 by decide, mul_one]
  rw [hs, Nat.div_eq_of_lt (by
    exact (Nat.lt_succ_self k).trans (Nat.lt_two_pow_self (n := k + 1))), Nat.sub_zero]

set_option backward.isDefEq.respectTransparency false in
theorem ambiguityOrder : ambiguityOrderStatement := by
  classical
  intro k χ w hk hχ
  rw [ComplexShiftLimits.maskOrder evenMask k χ w (fun p _ => prime_not_dvd_conductor hχ p)]
  have hP : (ResidueSpec.primesThrough (k + 1)).filter (· ∈ evenMask) =
      {⟨2, Nat.prime_two⟩} := by
    have htwo : (⟨2, Nat.prime_two⟩ : Nat.Primes) ∈ ResidueSpec.primesThrough (k + 1) := by
      change _ ∈ (Finset.range (k + 1 + 1)).subtype Nat.Prime
      rw [Finset.mem_subtype, Finset.mem_range]
      change 2 < k + 1 + 1
      omega
    ext p
    simp only [Finset.mem_filter, evenMask, Set.mem_singleton_iff, Finset.mem_singleton]
    exact ⟨And.right, fun h => ⟨h.symm ▸ htwo, h⟩⟩
  rw [hP, Finset.prod_singleton, two_mask_exponent]

theorem invariantFactor : invariantFactorStatement := by
  intro k a ℓ p hk hp χ w s ν hχ hd hs r hr
  have h := Quotient.invariantFactor evenMask a ℓ p hp χ w s ν hs r hr
  dsimp only at h ⊢
  rwa [hd, ambiguityOrder k χ w hk hχ] at h

end
end ComplexShiftLimits.EvenErasure
