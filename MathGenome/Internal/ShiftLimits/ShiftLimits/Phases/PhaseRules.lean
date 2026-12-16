import MathGenome.Internal.ShiftLimits.ShiftLimits.Phases.PhaseExtension
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Phases.PhaseRules
import Mathlib.Analysis.Normed.Lp.PiLp

open Filter
open scoped BigOperators Topology

namespace ShiftLimits.Phase

private theorem sqrt_sum_sq_div_le {s : Finset ℕ} {a b c : ℕ → ℝ}
    (ha : ∀ p, 0 ≤ a p) (hb : ∀ p, 0 ≤ b p) (hc : ∀ p, 0 ≤ c p)
    (hle : ∀ p ∈ s, a p ≤ b p + c p) :
    √(∑ p ∈ s, a p ^ 2 / (p : ℝ)) ≤
      √(∑ p ∈ s, b p ^ 2 / (p : ℝ)) + √(∑ p ∈ s, c p ^ 2 / (p : ℝ)) := by
  let weight (f : ℕ → ℝ) : PiLp 2 (fun _ : ↥s ↦ ℝ) :=
    WithLp.toLp 2 (fun p : ↥s ↦ f p / √(p.val : ℝ))
  have hnorm (f : ℕ → ℝ) :
      ‖weight f‖ = √(∑ p ∈ s, f p ^ 2 / (p : ℝ)) := by
    rw [PiLp.norm_eq_of_L2]
    congr 1
    rw [← Finset.sum_attach s (fun p ↦ f p ^ 2 / (p : ℝ))]
    apply Finset.sum_congr rfl
    intro p _
    simp [weight, Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt (Nat.cast_nonneg p.val)]
  rw [← hnorm a, ← hnorm b, ← hnorm c]
  refine le_trans ?_ (norm_add_le (weight b) (weight c))
  rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro p _
  change ‖a p / √(p.val : ℝ)‖ ^ 2 ≤
    ‖b p / √(p.val : ℝ) + c p / √(p.val : ℝ)‖ ^ 2
  rw [← add_div, Real.norm_of_nonneg (div_nonneg (ha _) (Real.sqrt_nonneg _)),
    Real.norm_of_nonneg (div_nonneg (add_nonneg (hb _) (hc _)) (Real.sqrt_nonneg _))]
  exact pow_le_pow_left₀ (div_nonneg (ha _) (Real.sqrt_nonneg _))
    (div_le_div_of_nonneg_right (hle p p.property) (Real.sqrt_nonneg _)) 2

theorem sqrt_delta_triangle (N : ℕ) (u v w : Phase) :
    √(delta N u w) ≤ √(delta N u v) + √(delta N v w) := by
  unfold delta
  apply sqrt_sum_sq_div_le (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    (fun _ ↦ norm_nonneg _)
  intro p _
  simpa only [dist_eq_norm] using dist_triangle (u p : ℂ) (v p : ℂ) (w p : ℂ)

private theorem norm_circle_mul_sub_mul_le (x y z w : Circle) :
    ‖(↑(x * y) : ℂ) - (↑(z * w) : ℂ)‖ ≤
      ‖(x : ℂ) - (z : ℂ)‖ + ‖(y : ℂ) - (w : ℂ)‖ := by
  simp only [Circle.coe_mul]
  calc
    ‖(x : ℂ) * y - (z : ℂ) * w‖ =
        ‖((x : ℂ) - z) * y + (z : ℂ) * ((y : ℂ) - w)‖ := by
      congr 1
      ring
    _ ≤ _ := by
      simpa only [norm_mul, Circle.norm_coe, mul_one, one_mul] using
        norm_add_le (((x : ℂ) - z) * y) ((z : ℂ) * ((y : ℂ) - w))

theorem sqrt_delta_mul (N : ℕ) (v₁ v₂ w₁ w₂ : Phase) :
    √(delta N (v₁ * v₂) (w₁ * w₂)) ≤ √(delta N v₁ w₁) + √(delta N v₂ w₂) := by
  unfold delta
  apply sqrt_sum_sq_div_le (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    (fun _ ↦ norm_nonneg _)
  intro p _
  simpa only [mul_eval] using norm_circle_mul_sub_mul_le (v₁ p) (v₂ p) (w₁ p) (w₂ p)

theorem delta_conj (N : ℕ) (v w : Phase) : delta N v.conj w.conj = delta N v w := by
  unfold delta
  apply Finset.sum_congr rfl
  intro p _
  rw [coe_conj_eval, coe_conj_eval, ← star_sub]
  exact congrArg (fun r : ℝ ↦ r ^ 2 / (p : ℝ)) (Complex.norm_conj _)

private theorem norm_one_sub_npow (z : Circle) (n : ℕ) :
    ‖(1 : ℂ) - (↑(z ^ n) : ℂ)‖ ≤ (n : ℝ) * ‖(1 : ℂ) - (z : ℂ)‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    calc
      ‖(1 : ℂ) - (↑(z ^ n * z) : ℂ)‖ ≤
          ‖(1 : ℂ) - (↑(z ^ n) : ℂ)‖ + ‖(1 : ℂ) - (z : ℂ)‖ := by
        simpa using norm_circle_mul_sub_mul_le 1 1 (z ^ n) z
      _ ≤ _ := by
        rw [Nat.cast_succ, add_mul, one_mul]
        exact add_le_add_left ih _

theorem norm_one_sub_zpow (z : Circle) (a : ℤ) :
    ‖(1 : ℂ) - (↑(z ^ a) : ℂ)‖ ≤ (a.natAbs : ℝ) * ‖(1 : ℂ) - (z : ℂ)‖ := by
  cases a with
  | ofNat n => simpa using norm_one_sub_npow z n
  | negSucc n =>
    have h (w : Circle) : ‖(1 : ℂ) - (w⁻¹ : Circle)‖ = ‖(1 : ℂ) - (w : ℂ)‖ := by
      rw [Circle.coe_inv_eq_conj]
      change ‖(1 : ℂ) - star (w : ℂ)‖ = _
      calc
        _ = ‖star ((1 : ℂ) - (w : ℂ))‖ := by rw [star_sub, star_one]
        _ = _ := Complex.norm_conj _
    rw [zpow_negSucc, h]
    exact norm_one_sub_npow z (n + 1)

theorem rowConditions_zpow (N : ℕ → ℕ) (g : ℕ → Phase) (a : ℤ)
    (h : RowConditions N g) : RowConditions N (fun j ↦ g j ^ a) := by
  obtain ⟨hpos, hN, hprime, C, hC⟩ := h
  refine ⟨hpos, hN, ?_, (a.natAbs : ℝ) ^ 2 * C, ?_⟩
  · intro p hp
    simpa only [zpow_eval, one_zpow] using (hprime p hp).zpow a
  · intro j
    have hpower : delta (N j) (g j ^ a) 1 ≤ (a.natAbs : ℝ) ^ 2 * delta (N j) (g j) 1 := by
      unfold delta
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro p _
      simp only [zpow_eval, one_eval, Circle.coe_one]
      rw [norm_sub_rev ((↑(g j p ^ a) : ℂ)) 1, norm_sub_rev ((g j p : ℂ)) 1,
        ← mul_div_assoc, ← mul_pow]
      exact div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (norm_one_sub_zpow (g j p) a) 2)
        (Nat.cast_nonneg p)
    exact hpower.trans (mul_le_mul_of_nonneg_left (hC j) (sq_nonneg _))

theorem prime_term_off_conductor (v : Phase) (χ : LocalUniformity.ModelCharacter)
    (t : ℝ) (p : ℕ) (hp : p.Prime) (hpd : ¬ p ∣ χ.character.conductor) :
    ‖(v p : ℂ) - (↑((characterStar χ * twist t) p) : ℂ)‖ ^ 2 / (p : ℝ) =
      2 * ((1 - ((v p : ℂ) * star (OrdinaryV89.characterTwist χ.character t p)).re) /
        (p : ℝ)) := by
  have ht : (↑((characterStar χ * twist t) p) : ℂ) =
      OrdinaryV89.characterTwist χ.character t p := by
    rw [mul_eval, Circle.coe_mul]
    exact congrArg₂ (· * ·) ((characterStar_apply_prime χ p hp).1 hpd)
      (twist_toArithmeticSequence t p hp.pos)
  have hn (z : Circle) : Complex.normSq (z : ℂ) = 1 := by
    rw [← Complex.sq_norm, Circle.norm_coe, one_pow]
  rw [Complex.sq_norm, Complex.normSq_sub, hn, hn, ht]
  simp only [Complex.star_def]
  ring

private theorem norm_sub_circle_le_two (v w : Circle) : ‖(v : ℂ) - (w : ℂ)‖ ≤ 2 := by
  simpa only [Circle.norm_coe, one_add_one_eq_two] using norm_sub_le (v : ℂ) (w : ℂ)

theorem prime_term_on_conductor (v : Phase) (χ : LocalUniformity.ModelCharacter)
    (t : ℝ) (p : ℕ) (_hp : p.Prime) (_hpd : p ∣ χ.character.conductor) :
    ‖(v p : ℂ) - (↑((characterStar χ * twist t) p) : ℂ)‖ ^ 2 / (p : ℝ) ≤
      4 / (p : ℝ) := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_circle_le_two (v p)
    ((characterStar χ * twist t) p)) 2
  norm_num at h
  exact div_le_div_of_nonneg_right h (Nat.cast_nonneg p)

private theorem characterTwist_eq_zero (χ : LocalUniformity.ModelCharacter)
    (t : ℝ) {p : ℕ} (hp : p.Prime) (hd : p ∣ χ.character.conductor) :
    OrdinaryV89.characterTwist χ.character t p = 0 := by
  have hn : ¬ IsUnit (p : ZMod (χ.level : ℕ)) := by
    rw [ZMod.isUnit_iff_coprime, hp.coprime_iff_not_dvd, ← χ.primitive]
    exact not_not_intro hd
  simp only [LocalUniformity.characterTwist, LocalUniformity.characterSequence,
    MulChar.map_nonunit χ.character hn, zero_mul]

private theorem distance_term_nonneg (v : Phase) (χ : LocalUniformity.ModelCharacter)
    (t : ℝ) {p : ℕ} (hp : p.Prime) :
    0 ≤ (1 - ((v p : ℂ) * star (OrdinaryV89.characterTwist χ.character t p)).re) /
      (p : ℝ) := by
  by_cases hd : p ∣ χ.character.conductor
  · rw [characterTwist_eq_zero χ t hp hd]
    simp
  · have heq := prime_term_off_conductor v χ t p hp hd
    have h := div_nonneg (sq_nonneg ‖(v p : ℂ) - (↑((characterStar χ * twist t) p) : ℂ)‖)
      (Nat.cast_nonneg (α := ℝ) p)
    rw [heq] at h
    linarith

theorem delta_le_pretentiousDistanceSq (N : ℕ) (v : Phase)
    (χ : LocalUniformity.ModelCharacter) (t X : ℝ) (hX : (N : ℝ) ≤ X) :
    delta N v (characterStar χ * twist t) ≤
      4 * OrdinaryV89.pretentiousDistanceSq v.toArithmeticSequence
        (OrdinaryV89.characterTwist χ.character t) X := by
  let s := (Finset.Icc 1 N).filter Nat.Prime
  let d (p : ℕ) := (1 - ((v p : ℂ) * star (OrdinaryV89.characterTwist χ.character t p)).re) /
    (p : ℝ)
  change (∑ p ∈ s, ‖(v p : ℂ) - (↑((characterStar χ * twist t) p) : ℂ)‖ ^ 2 / (p : ℝ)) ≤
    4 * ∑ p ∈ LocalUniformity.primesUpTo X, d p
  calc
    _ ≤ 4 * ∑ p ∈ s, d p := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro p hps
      have hp := (Finset.mem_filter.mp hps).2
      by_cases hd : p ∣ χ.character.conductor
      · have heq : d p = 1 / (p : ℝ) := by simp [d, characterTwist_eq_zero χ t hp hd]
        rw [heq, ← mul_div_assoc, mul_one]
        exact prime_term_on_conductor v χ t p hp hd
      · rw [prime_term_off_conductor v χ t p hp hd]
        exact mul_le_mul_of_nonneg_right (by norm_num) (distance_term_nonneg v χ t hp)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro p hps
        obtain ⟨hIcc, hp⟩ := Finset.mem_filter.mp hps
        obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hIcc
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hl, hu.trans (Nat.le_floor hX)⟩, hp⟩
      · intro p hps _
        exact distance_term_nonneg v χ t (Finset.mem_filter.mp hps).2

end ShiftLimits.Phase
