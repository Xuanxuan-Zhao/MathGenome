import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.CharacterPhase
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.RestrictedPhases
import Mathlib.Analysis.MeanInequalities

open scoped BigOperators

namespace ArithmeticShiftLaws

abbrev IsRestrictedPhaseRow := RestrictedPhasesSpec.IsRestrictedPhaseRow
abbrev IsRestrictedPhaseApproximable := RestrictedPhasesSpec.IsRestrictedPhaseApproximable
abbrev RestrictedPhaseApproximationTests := @RestrictedPhasesSpec.RestrictedPhaseApproximationTests

private theorem twist_add_apply (s t : ℝ) (n : ℕ) :
    twist (s + t) n = twist s n * twist t n := by
  change Circle.exp ((s + t) * Real.log (n : ℝ)) = _
  rw [add_mul, Circle.exp_add]
  rfl

private theorem twist_neg_apply (t : ℝ) (n : ℕ) :
    twist (-t) n = (twist t n)⁻¹ := by
  change Circle.exp (-t * Real.log (n : ℝ)) = _
  rw [neg_mul, Circle.exp_neg]
  rfl

private theorem twist_zero_apply (n : ℕ) : twist 0 n = 1 := by
  change Circle.exp (0 * Real.log (n : ℝ)) = 1
  simp

private theorem sqrt_sum_squares_add_le {s : Finset ℕ} {f g : ℕ → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hg : ∀ i ∈ s, 0 ≤ g i) :
    √(∑ i ∈ s, (f i + g i) ^ 2) ≤ √(∑ i ∈ s, f i ^ 2) + √(∑ i ∈ s, g i ^ 2) := by
  have h := Real.Lp_add_le_of_nonneg s (f := f) (g := g) (p := (2 : ℝ)) (by norm_num) hf hg
  simp only [← Real.sqrt_eq_rpow, Real.rpow_two] at h
  exact h

private theorem sqrt_primeDistance_mul (N : ℕ) (v₁ v₂ w₁ w₂ : Phase) :
    √(primeDistance N (fun n => v₁ n * v₂ n) (fun n => w₁ n * w₂ n)) ≤
      √(primeDistance N v₁ w₁) + √(primeDistance N v₂ w₂) := by
  let primes := (Finset.Icc 1 N).filter Nat.Prime
  let weight (v w : Phase) (p : ℕ) := ‖(v p : ℂ) - (w p : ℂ)‖ / √(p : ℝ)
  have weight_nonneg (v w : Phase) (p : ℕ) : 0 ≤ weight v w p :=
    div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
  have distance_eq (v w : Phase) : primeDistance N v w = ∑ p ∈ primes, weight v w p ^ 2 := by
    apply Finset.sum_congr rfl
    intro p _
    simp only [weight, div_pow, Real.sq_sqrt (Nat.cast_nonneg p)]
  have weight_mul (p : ℕ) :
      weight (fun n => v₁ n * v₂ n) (fun n => w₁ n * w₂ n) p ≤
        weight v₁ w₁ p + weight v₂ w₂ p := by
    dsimp only [weight]
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    simp only [Circle.coe_mul]
    have split :
        (v₁ p : ℂ) * v₂ p - (w₁ p : ℂ) * w₂ p =
          ((v₁ p : ℂ) - w₁ p) * v₂ p + (w₁ p : ℂ) * ((v₂ p : ℂ) - w₂ p) := by
      ring
    rw [split]
    simpa only [norm_mul, Circle.norm_coe, mul_one, one_mul] using norm_add_le
      (((v₁ p : ℂ) - w₁ p) * v₂ p) ((w₁ p : ℂ) * ((v₂ p : ℂ) - w₂ p))
  simp only [distance_eq]
  apply le_trans (b := √(∑ p ∈ primes, (weight v₁ w₁ p + weight v₂ w₂ p) ^ 2))
  · apply Real.sqrt_le_sqrt
    apply Finset.sum_le_sum
    intro p _
    exact pow_le_pow_left₀
      (weight_nonneg (fun n => v₁ n * v₂ n) (fun n => w₁ n * w₂ n) p) (weight_mul p) 2
  · exact sqrt_sum_squares_add_le (s := primes) (f := weight v₁ w₁) (g := weight v₂ w₂)
      (fun p _ => weight_nonneg v₁ w₁ p) (fun p _ => weight_nonneg v₂ w₂ p)

theorem IsRestrictedPhaseRow.mul {N : ℕ → ℕ} {v w : ℕ → Phase}
    (hv : IsRestrictedPhaseRow N v) (hw : IsRestrictedPhaseRow N w) :
    IsRestrictedPhaseRow N (fun j n => v j n * w j n) := by
  obtain ⟨hv_multiplicative, C, s, hs⟩ := hv
  obtain ⟨hw_multiplicative, D, t, ht⟩ := hw
  refine ⟨?_, 2 * (C + D), fun j => s j + t j, ?_⟩
  · intro j
    refine ⟨?_, ?_⟩
    · change v j 1 * w j 1 = 1
      rw [(hv_multiplicative j).1, (hw_multiplicative j).1, one_mul]
    intro a b ha hb hab
    change v j (a * b) * w j (a * b) = (v j a * w j a) * (v j b * w j b)
    rw [(hv_multiplicative j).2 a b ha hb hab, (hw_multiplicative j).2 a b ha hb hab]
    exact mul_mul_mul_comm _ _ _ _
  · intro j
    have hC : 0 ≤ C := (abs_nonneg _).trans (hs j).1
    have hD : 0 ≤ D := (abs_nonneg _).trans (ht j).1
    refine ⟨(abs_add_le _ _).trans ((add_le_add (hs j).1 (ht j).1).trans (by linarith)), ?_⟩
    have h := sqrt_primeDistance_mul (N j) (v j) (w j)
      (fun n => twist (s j) n) (fun n => twist (t j) n)
    simp only [← twist_add_apply] at h
    have hroot : √(primeDistance (N j) (fun n => v j n * w j n)
        (fun n => twist (s j + t j) n)) ≤ √C + √D :=
      h.trans (add_le_add (Real.sqrt_le_sqrt (hs j).2) (Real.sqrt_le_sqrt (ht j).2))
    exact ((Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp
      hroot).trans (by
        nlinarith [Real.sq_sqrt hC, Real.sq_sqrt hD, sq_nonneg (√C - √D)])

theorem IsRestrictedPhaseRow.prod {ι : Type*} {N : ℕ → ℕ} (s : Finset ι)
    (v : ι → ℕ → Phase) (h : ∀ i ∈ s, IsRestrictedPhaseRow N (v i)) :
    IsRestrictedPhaseRow N (fun j n => ∏ i ∈ s, v i j n) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    refine ⟨fun j => ⟨rfl, fun a b ha hb hab => (one_mul 1).symm⟩, 0, fun _ => 0, ?_⟩
    intro j
    simp [CharacterPhaseSpec.primeDistance, twist_zero_apply]
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem IsRestrictedPhaseRow.conj {N : ℕ → ℕ} {v : ℕ → Phase}
    (hv : IsRestrictedPhaseRow N v) :
    IsRestrictedPhaseRow N (fun j n => (v j n)⁻¹) := by
  obtain ⟨hv_multiplicative, C, t, ht⟩ := hv
  refine ⟨?_, C, fun j => -t j, ?_⟩
  · intro j
    refine ⟨?_, ?_⟩
    · change (v j 1)⁻¹ = 1
      rw [(hv_multiplicative j).1, inv_one]
    intro a b ha hb hab
    change (v j (a * b))⁻¹ = (v j a)⁻¹ * (v j b)⁻¹
    rw [(hv_multiplicative j).2 a b ha hb hab, mul_inv]
  · intro j
    refine ⟨by simpa only [abs_neg] using (ht j).1, le_trans (le_of_eq ?_) (ht j).2⟩
    apply Finset.sum_congr rfl
    intro p _
    simp only [twist_neg_apply, Circle.coe_inv_eq_conj]
    rw [← map_sub, Complex.norm_conj]

end ArithmeticShiftLaws
