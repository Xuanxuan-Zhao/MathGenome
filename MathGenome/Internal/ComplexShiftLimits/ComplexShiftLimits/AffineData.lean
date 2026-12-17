import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.AffineData
import MathGenome.Internal.ShiftLimits.ShiftLimits.Phases.PhaseExtension

open scoped BigOperators

namespace ComplexShiftLimits

noncomputable section

abbrev AffineForms := AffineDataSpec.AffineForms
abbrev affineArgument := @AffineDataSpec.affineArgument
abbrev affineRatio := @AffineDataSpec.affineRatio
abbrev AffineRow := AffineDataSpec.AffineRow
abbrev affineSummand := @AffineDataSpec.affineSummand
abbrev affineCorrelation := @AffineDataSpec.affineCorrelation
abbrev affineDistance := AffineDataSpec.affineDistance
abbrev affineDistanceZero := AffineDataSpec.affineDistanceZero

private theorem affineArgument_pos_of_intercepts_lt {k : ℕ} (forms : AffineForms k)
    {n : ℕ} (hn : (∑ j, (forms.intercept j).natAbs) < n) (j : Fin k) :
    0 < affineArgument forms j (n : ℤ) := by
  have habs : (forms.intercept j).natAbs ≤ ∑ i, (forms.intercept i).natAbs :=
    Finset.single_le_sum (fun i _ => Nat.zero_le (forms.intercept i).natAbs)
      (Finset.mem_univ j)
  have hneg : -(forms.intercept j) ≤ ((forms.intercept j).natAbs : ℤ) := by
    simpa using (Int.le_natAbs (a := -(forms.intercept j)))
  have hslope : (1 : ℤ) ≤ ((forms.slope j : ℕ) : ℤ) := by
    exact_mod_cast (forms.slope j).property
  have hmul := mul_le_mul_of_nonneg_right hslope (Int.natCast_nonneg n)
  unfold affineArgument AffineDataSpec.affineArgument
  omega

theorem affineEndpointCost : AffineDataSpec.affineEndpointCostStatement := by
  intro k q₀ forms row N F hbounded hagree
  let B : ℕ := ∑ j, (forms.intercept j).natAbs
  let extended (n : ℕ) : ℂ :=
    row.weight (n : ℤ) * ∏ j, F j (affineArgument forms j (n : ℤ))
  let error (n : ℕ) : ℂ := extended n - affineSummand forms row n
  let interval := Finset.Icc 1 (N : ℕ)
  let boundary := interval.filter (· ≤ B)
  have hzero (n : ℕ) (hn : ∀ j, 0 < affineArgument forms j (n : ℤ)) :
      error n = 0 := by
    unfold error extended affineSummand AffineDataSpec.affineSummand
    rw [dite_eq_left hn, sub_eq_zero]
    congr 1
    apply Finset.prod_congr rfl
    intro j _
    let m : ShiftSpec.Positive :=
      ⟨(affineArgument forms j (n : ℤ)).toNat, Int.pos_iff_toNat_pos.mp (hn j)⟩
    have hm : ((m : ℕ) : ℤ) = affineArgument forms j (n : ℤ) :=
      Int.toNat_of_nonneg (hn j).le
    exact hm ▸ hagree j m
  have herror (n : ℕ) : ‖error n‖ ≤ 1 := by
    by_cases hn : ∀ j, 0 < affineArgument forms j (n : ℤ)
    · rw [hzero n hn, norm_zero]
      exact zero_le_one
    · unfold error affineSummand AffineDataSpec.affineSummand
      rw [dite_eq_right hn, sub_zero]
      unfold extended
      rw [norm_mul, Complex.norm_prod]
      calc
        _ ≤ 1 * (∏ j, ‖F j (affineArgument forms j (n : ℤ))‖) :=
          mul_le_mul_of_nonneg_right (row.weightBounded _) (by positivity)
        _ ≤ 1 := by
          rw [one_mul]
          exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun j _ => hbounded j _)
  have hsum : (∑ n ∈ interval, error n) = ∑ n ∈ boundary, error n := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro n hn hnot
    have hnB : B < n := by
      by_contra! h
      exact hnot (Finset.mem_filter.mpr ⟨hn, h⟩)
    exact hzero n (affineArgument_pos_of_intercepts_lt forms hnB)
  have hcard : boundary.card ≤ B := by
    calc
      boundary.card ≤ (Finset.Icc 1 B).card := by
        apply Finset.card_le_card
        intro n hn
        obtain ⟨hn', hnB⟩ := Finset.mem_filter.mp hn
        exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn').1, hnB⟩
      _ = B := by simp
  change ‖(∑ n ∈ interval, extended n) / ((N : ℕ) : ℂ) -
      (∑ n ∈ interval, affineSummand forms row n) / ((N : ℕ) : ℂ)‖ ≤
      (B : ℝ) / ((N : ℕ) : ℝ)
  rw [← sub_div, ← Finset.sum_sub_distrib]
  change ‖(∑ n ∈ interval, error n) / ((N : ℕ) : ℂ)‖ ≤ _
  rw [norm_div, Complex.norm_natCast, hsum]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  calc
    ‖∑ n ∈ boundary, error n‖ ≤ ∑ n ∈ boundary, ‖error n‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ boundary, (1 : ℝ) := Finset.sum_le_sum (fun n _ => herror n)
    _ = (boundary.card : ℝ) := by simp
    _ ≤ (B : ℝ) := by exact_mod_cast hcard

private theorem twist_neg_coe (t : ℝ) (p : ℕ) :
    (ShiftSpec.twist (-t) p : ℂ) = star (ShiftSpec.twist t p : ℂ) := by
  change (Circle.exp (-t * Real.log (p : ℝ)) : ℂ) =
    star (Circle.exp (t * Real.log (p : ℝ)) : ℂ)
  rw [neg_mul, Circle.exp_neg, Circle.coe_inv_eq_conj]
  rfl

theorem affineDistanceDelta : AffineDataSpec.affineDistanceDeltaStatement := by
  intro N v χ t
  unfold ShiftSpec.delta ShiftLimits.Phase.delta AffineDataSpec.affineDistance
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  have hp' := (Finset.mem_filter.mp hp).2
  simp only [max_eq_left hp'.one_lt.le, ShiftLimits.Phase.mul_eval, Circle.coe_mul]
  let w : Circle := ResidueSpec.characterStar χ p * ShiftSpec.twist t p
  have hstar : star (w : ℂ) =
      star (ResidueSpec.characterStar χ p : ℂ) * (ShiftSpec.twist (-t) p : ℂ) := by
    simp [w, twist_neg_coe, star_mul, mul_comm]
  have hnorm : ‖(v p : ℂ) - (w : ℂ)‖ =
      ‖(v p : ℂ) * star (w : ℂ) - 1‖ := by
    have hinv : (w : ℂ) * star (w : ℂ) = 1 := by
      rw [← show ((w⁻¹ : Circle) : ℂ) = star (w : ℂ) from Circle.coe_inv_eq_conj w,
        ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one]
    calc
      ‖(v p : ℂ) - (w : ℂ)‖ =
          ‖((v p : ℂ) - (w : ℂ)) * star (w : ℂ)‖ := by
        rw [norm_mul, norm_star, Circle.norm_coe, mul_one]
      _ = _ := by rw [sub_mul, hinv]
  have hu : ‖(v p : ℂ) * star (w : ℂ)‖ = 1 := by simp
  change ‖(v p : ℂ) - (w : ℂ)‖ ^ 2 / (p : ℝ) = _
  rw [hnorm, Complex.norm_sub_one_sq_eq_of_norm_eq_one hu, hstar, ← mul_assoc, mul_div_assoc]
  rfl

theorem affineDistanceZeroCost : AffineDataSpec.affineDistanceZeroCostStatement := by
  intro N f χ t hf
  classical
  let primes := (Finset.Icc 1 N).filter Nat.Prime
  let diff (p : ℕ) : ℝ :=
    (1 - (f ⟨max p 1, by omega⟩ * star (χ.character (p : ZMod (χ.level : ℕ))) *
      (ShiftSpec.twist (-t) p : ℂ)).re) / (p : ℝ) -
    (1 - (f ⟨max p 1, by omega⟩ * star (ResidueSpec.characterStar χ p : ℂ) *
      (ShiftSpec.twist (-t) p : ℂ)).re) / (p : ℝ)
  let ramified := primes.filter (· ∣ χ.character.conductor)
  have hsum : (∑ p ∈ primes, diff p) = ∑ p ∈ ramified, diff p := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro p hp hnot
    have hp' := (Finset.mem_filter.mp hp).2
    have hnd : ¬ p ∣ χ.character.conductor := fun hd =>
      hnot (Finset.mem_filter.mpr ⟨hp, hd⟩)
    have heq := (ShiftLimits.Phase.characterStar_apply_prime χ p hp').1 hnd
    change (ResidueSpec.characterStar χ p : ℂ) =
      χ.character (p : ZMod (χ.level : ℕ)) at heq
    simp [diff, heq]
  have hmem (p : ℕ) (hp : p ∈ ramified) : p ∈ χ.character.conductor.primeFactors := by
    obtain ⟨hp', hd⟩ := Finset.mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨(Finset.mem_filter.mp hp').2, hd,
      χ.primitive.trans_ne χ.level.ne_zero⟩
  have hdiff (p : ℕ) (hp : p ∈ ramified) : |diff p| ≤ 1 / (p : ℝ) := by
    obtain ⟨hp', hd⟩ := Finset.mem_filter.mp hp
    have hprime := (Finset.mem_filter.mp hp').2
    have hz : χ.character (p : ZMod (χ.level : ℕ)) = 0 :=
      χ.character.map_nonunit (fun h =>
        (ZMod.isUnit_prime_iff_not_dvd hprime).1 h (χ.primitive ▸ hd))
    have hc := (ShiftLimits.Phase.characterStar_apply_prime χ p hprime).2 hd
    change ResidueSpec.characterStar χ p = 1 at hc
    let z : ℂ := f ⟨max p 1, by omega⟩ * (ShiftSpec.twist (-t) p : ℂ)
    have heq : diff p = z.re / (p : ℝ) := by
      simp only [diff, hz, hc, star_zero, mul_zero, Circle.coe_one, star_one, mul_one]
      change (1 - (0 * (ShiftSpec.twist (-t) p : ℂ)).re) / (p : ℝ) -
        (1 - z.re) / (p : ℝ) = _
      rw [zero_mul, Complex.zero_re, sub_zero, ← sub_div]
      congr 1
      ring
    have hnorm : ‖z‖ ≤ 1 := by simpa [z, norm_mul] using hf ⟨max p 1, by omega⟩
    rw [heq, abs_div, abs_of_nonneg (Nat.cast_nonneg p : (0 : ℝ) ≤ (p : ℝ))]
    exact div_le_div_of_nonneg_right ((Complex.abs_re_le_norm z).trans hnorm)
      (Nat.cast_nonneg p)
  unfold AffineDataSpec.affineDistanceZero AffineDataSpec.affineDistance
  rw [← Finset.sum_sub_distrib]
  change |∑ p ∈ primes, diff p| ≤ _
  rw [hsum]
  calc
    |∑ p ∈ ramified, diff p| ≤ ∑ p ∈ ramified, |diff p| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ ramified, 1 / (p : ℝ) := Finset.sum_le_sum hdiff
    _ ≤ ∑ p ∈ χ.character.conductor.primeFactors, 1 / (p : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => hmem p hp)
        (fun p _ _ => by positivity)

end
end ComplexShiftLimits
