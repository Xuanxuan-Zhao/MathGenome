import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.HProgression

namespace ArithmeticShiftLaws.HProgression

open Finset
open ArithmeticFunction
open scoped ArithmeticFunction

noncomputable def progressionPsi {Q : ℕ} (b : ZMod Q) (x : ℝ) : ℝ :=
  Spec.progressionPsi b x

noncomputable def progressionConstant (Q : ℕ) : ℝ :=
  Spec.progressionConstant Q

noncomputable def higherPrimePowers {Q : ℕ} (b : ZMod Q) (x : ℝ) : ℝ :=
  Spec.higherPrimePowers b x

private theorem residueClass_apply {Q : ℕ} (b : ZMod Q) (n : ℕ) :
    vonMangoldt.residueClass b n = if (n : ZMod Q) = b then Λ n else 0 := by
  by_cases h : (n : ZMod Q) = b <;> simp [vonMangoldt.residueClass, h]

theorem progressionPsi_eq_sum {Q : ℕ} (b : ZMod Q) (x : ℝ) :
    progressionPsi b x = ∑ n ∈ (Ioc 0 ⌊x⌋₊).filter (fun n : ℕ ↦ (n : ZMod Q) = b), Λ n := by
  simp only [progressionPsi, Spec.progressionPsi, sum_filter, residueClass_apply]

theorem progressionPsi_monotone {Q : ℕ} (b : ZMod Q) : Monotone (progressionPsi b) := by
  intro x y hxy
  unfold progressionPsi Spec.progressionPsi
  exact sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_right (Nat.floor_mono hxy))
    (fun n _ _ ↦ vonMangoldt.residueClass_nonneg b n)

theorem progressionPsi_bounds {Q : ℕ} (b : ZMod Q) {x : ℝ} (hx : 1 ≤ x) :
    0 ≤ progressionPsi b x ∧ progressionPsi b x ≤ (Real.log 4 + 4) * x := by
  unfold progressionPsi Spec.progressionPsi
  refine ⟨sum_nonneg (fun n _ ↦ vonMangoldt.residueClass_nonneg b n), ?_⟩
  calc
    _ ≤ Chebyshev.psi x := sum_le_sum fun n _ ↦ vonMangoldt.residueClass_le b n
    _ ≤ _ := Chebyshev.psi_le_const_mul_self (zero_le_one.trans hx)

theorem primeSum_bound {x : ℝ} (hx : 1 ≤ x) :
    (∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime, Real.log p) ≤ Real.log 4 * x :=
  Chebyshev.theta_le_log4_mul_x (zero_le_one.trans hx)

open Classical in
private theorem sum_split_prime_powers (s : Finset ℕ) (f : ℕ → ℝ)
    (hf : ∀ n, ¬ IsPrimePow n → f n = 0) :
    ∑ n ∈ s, f n = (∑ n ∈ s.filter Nat.Prime, f n) +
      ∑ n ∈ s.filter (fun n ↦ ∃ p k : ℕ, p.Prime ∧ 2 ≤ k ∧ p ^ k = n), f n := by
  rw [← sum_filter_add_sum_filter_not s Nat.Prime f]
  congr 1
  symm
  apply sum_subset
  · intro n hn
    obtain ⟨hn, p, k, _, hk, rfl⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨hn, Nat.Prime.not_prime_pow hk⟩
  · intro n hn hnHigher
    obtain ⟨hn, hnPrime⟩ := mem_filter.mp hn
    apply hf
    intro hpow
    obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).mp hpow
    have hk₂ : 2 ≤ k := by
      by_contra h
      have : k = 1 := by omega
      subst k
      exact hnPrime (by simpa using hp)
    exact hnHigher (mem_filter.mpr ⟨hn, p, k, hp, hk₂, rfl⟩)

theorem progressionPsi_split {Q : ℕ} (b : ZMod Q) (x : ℝ) :
    progressionPsi b x =
      (∑ p ∈ (Ioc 0 ⌊x⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ (p : ZMod Q) = b), Real.log p) +
        higherPrimePowers b x := by
  unfold progressionPsi Spec.progressionPsi higherPrimePowers Spec.higherPrimePowers
  rw [sum_split_prime_powers _ _ (fun n hn ↦ by
    simp [residueClass_apply, vonMangoldt_eq_zero_iff.mpr hn])]
  congr 1
  rw [← filter_filter]
  conv_rhs => rw [sum_filter]
  refine sum_congr rfl fun p hp ↦ ?_
  have hpPrime := (mem_filter.mp hp).2
  rw [residueClass_apply, vonMangoldt_apply_prime hpPrime]

theorem higherPrimePowers_bounds {Q : ℕ} (b : ZMod Q) {x : ℝ} (hx : 1 ≤ x) :
    0 ≤ higherPrimePowers b x ∧
      higherPrimePowers b x ≤ 2 * Real.sqrt x * (1 + Real.log x) ^ 2 := by
  classical
  unfold higherPrimePowers Spec.higherPrimePowers
  refine ⟨sum_nonneg (fun n _ ↦ vonMangoldt.residueClass_nonneg b n), ?_⟩
  have hsplit := sum_split_prime_powers (Ioc 0 ⌊x⌋₊) (fun n ↦ Λ n)
    (fun _ hn ↦ vonMangoldt_eq_zero_iff.mpr hn)
  have hprime : (∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime, Λ p) = Chebyshev.theta x := by
    unfold Chebyshev.theta
    exact sum_congr rfl fun p hp ↦ vonMangoldt_apply_prime (mem_filter.mp hp).2
  rw [show (∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n) = Chebyshev.psi x from rfl, hprime] at hsplit
  calc
    _ ≤ ∑ n ∈ (Ioc 0 ⌊x⌋₊).filter (fun n ↦ ∃ p k : ℕ, p.Prime ∧ 2 ≤ k ∧ p ^ k = n), Λ n := by
      exact sum_le_sum fun n _ ↦ vonMangoldt.residueClass_le b n
    _ = Chebyshev.psi x - Chebyshev.theta x := eq_sub_of_add_eq' hsplit.symm
    _ ≤ 2 * Real.sqrt x * Real.log x :=
      (le_abs_self _).trans (Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log hx)
    _ ≤ _ := by
      gcongr
      have hlog := Real.log_nonneg hx
      nlinarith [sq_nonneg (Real.log x)]

end ArithmeticShiftLaws.HProgression
