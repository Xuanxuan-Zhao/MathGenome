import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.CharacterPhase
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ACharacterLaws
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.RingTheory.Int.Basic

open scoped BigOperators

namespace ArithmeticShiftLaws

noncomputable section

abbrev stripModulusPrimes := ACharacterLawsSpec.stripModulusPrimes
abbrev inducingModelCharacter := @ACharacterLawsSpec.inducingModelCharacter

theorem characterStar_apply_coprime {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (n : ℕ) (hn : 0 < n) (hc : n.Coprime q) :
    (characterStar χ n : ℂ) = χ (n : ZMod q) := by
  induction n using Nat.recOnMul with
  | zero => exact (Nat.lt_irrefl 0 hn).elim
  | one => simp
  | prime p hp =>
      rw [characterStar_apply_prime χ p hp, ite_eq_right (hp.coprime_iff_not_dvd.mp hc)]
  | mul a b ia ib =>
      obtain ⟨ha, hb⟩ := Nat.coprime_mul_iff_left.mp hc
      have ha' := Nat.pos_of_mul_pos_right hn
      have hb' := Nat.pos_of_mul_pos_left hn
      rw [(characterStar χ).map_mul ha' hb', Circle.coe_mul, ia ha' ha, ib hb' hb,
        Nat.cast_mul, map_mul]

private theorem primePart_mul_complement {q n : ℕ} (hn : n ≠ 0) :
    primePart q.primeFactors n *
      (∏ p ∈ n.primeFactors.filter (fun p => p ∉ q.primeFactors), p ^ n.factorization p) =
      n := by
  have hpart : (∏ p ∈ n.primeFactors.filter (fun p => p ∈ q.primeFactors),
        p ^ n.factorization p) = primePart q.primeFactors n := by
    apply Finset.prod_subset (fun p hp => (Finset.mem_filter.mp hp).2)
    intro p hp hnot
    have hp' : p ∉ n.primeFactors := fun h => hnot (Finset.mem_filter.mpr ⟨h, hp⟩)
    rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at hp'
    simp [hp']
  rw [← hpart, Finset.prod_filter_mul_prod_filter_not]
  exact (Nat.prod_primeFactors_pow_factorization hn).symm

private theorem phase_prod_eq_one (f : CompletePhase) (S : Finset ℕ) (a : ℕ → ℕ)
    (ha : ∀ p ∈ S, 0 < a p) (hf : ∀ p ∈ S, f (a p) = 1) :
    f (∏ p ∈ S, a p) = 1 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S hp ih =>
      have hsub : S ⊆ insert p S := fun x hx => Finset.mem_insert_of_mem hx
      rw [Finset.prod_insert hp,
        f.map_mul (ha p (Finset.mem_insert_self p S))
          (Finset.prod_pos fun x hx => ha x (hsub hx)),
        hf p (Finset.mem_insert_self p S),
        ih (fun x hx => ha x (hsub hx)) (fun x hx => hf x (hsub hx)), one_mul]

private theorem phase_pow_eq_one (f : CompletePhase) {p : ℕ} (hp : 0 < p)
    (h : f p = 1) (k : ℕ) : f (p ^ k) = 1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, f.map_mul (pow_pos hp k) hp, ih, h, one_mul]

theorem characterStar_apply_stripModulusPrimes {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (n : ℕ) (hn : 0 < n) :
    0 < stripModulusPrimes q n ∧ (stripModulusPrimes q n).Coprime q ∧
    (characterStar χ n : ℂ) = χ (stripModulusPrimes q n : ZMod q) := by
  let S := n.primeFactors.filter (fun p => p ∉ q.primeFactors)
  let a := fun p => p ^ n.factorization p
  have hpart : 0 < primePart q.primeFactors n :=
    Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  have hab : primePart q.primeFactors n * (∏ p ∈ S, a p) = n :=
    primePart_mul_complement hn.ne'
  have hstrip : stripModulusPrimes q n = ∏ p ∈ S, a p :=
    (Nat.eq_div_of_mul_eq_right hpart.ne' hab).symm
  have hs : 0 < stripModulusPrimes q n := by
    rw [hstrip]
    exact Finset.prod_pos fun p hp =>
      pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos _
  have hc : (stripModulusPrimes q n).Coprime q := by
    rw [hstrip]
    apply Nat.coprime_prod_left_iff.mpr
    intro p hp
    obtain ⟨hpn, hpq⟩ := Finset.mem_filter.mp hp
    have hprime := Nat.prime_of_mem_primeFactors hpn
    have hnd : ¬ p ∣ q := fun hd =>
      hpq ((Nat.mem_primeFactors_of_ne_zero (NeZero.ne q)).mpr ⟨hprime, hd⟩)
    exact (hprime.coprime_iff_not_dvd.mpr hnd).pow_left _
  have hvalue : characterStar χ (primePart q.primeFactors n) = 1 := by
    apply phase_prod_eq_one
    · intro p hp
      exact pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
    · intro p hp
      obtain ⟨hpp, hd, _⟩ := Nat.mem_primeFactors.mp hp
      apply phase_pow_eq_one _ hpp.pos
      rw [← Circle.coe_eq_one, characterStar_apply_prime χ p hpp, ite_eq_left hd]
  have hn' : primePart q.primeFactors n * stripModulusPrimes q n = n :=
    hstrip.symm ▸ hab
  refine ⟨hs, hc, ?_⟩
  conv_lhs => rw [← hn', (characterStar χ).map_mul hpart hs, hvalue, one_mul]
  exact characterStar_apply_coprime χ _ hs hc

theorem inducingModelCharacter_changeLevel {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    (↑(inducingModelCharacter χ).level : ℕ) = characterConductor χ ∧
    ∃ h : (↑(inducingModelCharacter χ).level : ℕ) ∣ q,
      (inducingModelCharacter χ).character.changeLevel h = χ :=
  ⟨rfl, χ.conductor_dvd_level, χ.changeLevel_primitiveCharacter⟩

theorem inducingModelCharacter_apply {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (a : ℤ) (ha : IsCoprime a (q : ℤ)) :
    (inducingModelCharacter χ).character (a : ZMod (inducingModelCharacter χ).level) =
      χ (a : ZMod q) :=
  χ.primitiveCharacter_apply_of_isCoprime ha

theorem characterStar_eq_model (ξ : LocalUniformity.ModelCharacter) :
    characterStar ξ.character = ShiftLimits.Phase.characterStar ξ := rfl

theorem characterStar_eq_inducingModel_of_coprime {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (n : ℕ) (hn : 0 < n) (hc : n.Coprime q) :
    characterStar χ n = ShiftLimits.Phase.characterStar (inducingModelCharacter χ) n := by
  let ξ := inducingModelCharacter χ
  have hcop : n.Coprime (ξ.level : ℕ) := hc.coprime_dvd_right χ.conductor_dvd_level
  apply Subtype.ext
  change (characterStar χ n : ℂ) = (ShiftLimits.Phase.characterStar ξ n : ℂ)
  rw [← characterStar_eq_model, characterStar_apply_coprime χ n hn hc,
    characterStar_apply_coprime ξ.character n hn hcop]
  simpa only [Int.cast_natCast] using
    (inducingModelCharacter_apply χ (n : ℤ) (Int.isCoprime_iff_nat_coprime.mpr (by simpa using hc))).symm

private theorem phase_term_le (z w : Circle) (p : ℕ) :
    ‖(z : ℂ) - (w : ℂ)‖ ^ 2 / (p : ℝ) ≤ 4 / (p : ℝ) := by
  have h : ‖(z : ℂ) - (w : ℂ)‖ ≤ 2 := by
    simpa only [Circle.norm_coe, one_add_one_eq_two] using norm_sub_le (z : ℂ) (w : ℂ)
  exact div_le_div_of_nonneg_right (by nlinarith [norm_nonneg ((z : ℂ) - (w : ℂ))])
    (Nat.cast_nonneg p)

theorem primeDistance_change_modulus_primes {q : ℕ} [NeZero q] (N : ℕ)
    (f g g' : Phase) (h : ∀ p : ℕ, p.Prime → ¬ p ∣ q → g p = g' p) :
    |primeDistance N f g - primeDistance N f g'| ≤
      4 * ∑ p ∈ q.primeFactors, (1 : ℝ) / (p : ℝ) := by
  let S := (Finset.Icc 1 N).filter Nat.Prime
  let term (v : Phase) (p : ℕ) := ‖(f p : ℂ) - (v p : ℂ)‖ ^ 2 / (p : ℝ)
  change |(∑ p ∈ S, term g p) - ∑ p ∈ S, term g' p| ≤ _
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  calc
    |∑ p ∈ S, (term g p - term g' p)| ≤
        ∑ p ∈ S, |term g p - term g' p| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ S, if p ∣ q then 4 * (1 / (p : ℝ)) else 0 := by
      apply Finset.sum_le_sum
      intro p hp
      have hprime : p.Prime := (Finset.mem_filter.mp hp).2
      by_cases hd : p ∣ q
      · rw [ite_eq_left hd, mul_one_div, abs_le]
        have h₁ : term g p ≤ 4 / (p : ℝ) := phase_term_le (f p) (g p) p
        have h₂ : term g' p ≤ 4 / (p : ℝ) := phase_term_le (f p) (g' p) p
        have h₃ : 0 ≤ term g p := by dsimp [term]; positivity
        have h₄ : 0 ≤ term g' p := by dsimp [term]; positivity
        constructor <;> linarith
      · simp [hd, term, h p hprime hd]
    _ ≤ ∑ p ∈ q.primeFactors, 4 * (1 / (p : ℝ)) := by
      rw [← Finset.sum_filter]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro p hp
        obtain ⟨hp, hd⟩ := Finset.mem_filter.mp hp
        exact (Nat.mem_primeFactors_of_ne_zero (NeZero.ne q)).mpr
          ⟨(Finset.mem_filter.mp hp).2, hd⟩
      · intros
        positivity

theorem primeDistance_inducingModel {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (N : ℕ) (f : Phase) (t : ℝ) :
    |primeDistance N f (fun n => (characterStar χ * twist t) n) -
      primeDistance N f
        (fun n => (ShiftLimits.Phase.characterStar (inducingModelCharacter χ) * twist t) n)| ≤
      4 * ∑ p ∈ q.primeFactors, (1 : ℝ) / (p : ℝ) := by
  apply primeDistance_change_modulus_primes
  intro p hp hd
  simp only [ShiftLimits.Phase.mul_eval,
    characterStar_eq_inducingModel_of_coprime χ p hp.pos (hp.coprime_iff_not_dvd.mpr hd)]

end

end ArithmeticShiftLaws
