import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.LegendreEquation
import Mathlib.Analysis.Real.Pi.Wallis

namespace JointExpansions.AN16
open Real Real.Wallis AN13

private lemma wallisIdentity (j : ℕ) :
    W j * (2 * j + 1) * ((4 ^ j : ℝ)⁻¹ * ((2*j).choose j : ℝ)) ^ 2 = 1 := by
  have h := Nat.choose_mul_factorial_mul_factorial (show j ≤ 2*j by omega)
  rw [show 2*j-j = j by omega] at h
  have hp : (0 : ℝ) < (2*j).choose j := by
    exact_mod_cast Nat.choose_pos (by omega : j ≤ 2*j)
  rw [W_eq_factorial_ratio, ← h, pow_mul, show (2:ℝ)^4 = 4^2 by norm_num, pow_right_comm]
  push_cast
  field_simp

theorem wallisBounds (j : ℕ) (hj : 1 ≤ j) :
    let b := (4 ^ j : ℝ)⁻¹ * ((2*j).choose j : ℝ)
    2 / (π * (2 * j + 1)) ≤ b ^ 2 ∧ b ^ 2 ≤ 1 / (π * j) := by
  intro b
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
  have h : W j * (2 * j + 1) * b ^ 2 = 1 := wallisIdentity j
  have hu : π * j ≤ W j * (2 * j + 1) := by
    calc
      _ ≤ (2 * (j:ℝ) + 1) / (2 * j + 2) * (π / 2) * (2 * j + 1) := by
        field_simp
        nlinarith [pi_pos]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_W j) (by positivity)
  constructor
  · apply (div_le_iff₀ (by positivity)).mpr
    have ht := mul_le_mul_of_nonneg_right (W_le j)
      (show 0 ≤ (2 * (j:ℝ) + 1) * b ^ 2 by positivity)
    linarith
  · apply (le_div_iff₀ (by positivity)).mpr
    rw [mul_comm, ← h]
    exact mul_le_mul_of_nonneg_right hu (sq_nonneg _)

theorem evenMultiplierBounds :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ j : ℕ,
      let l : ℝ := 2 * j
      let w := Real.sqrt (1 + l * (l + 1)) * |(legendre (2*j)).eval 0| ^ 2
      c ≤ w ∧ w ≤ C := by
  refine ⟨min 1 (1 / π), max 1 (3 / π), by positivity, by positivity, ?_⟩
  intro j
  dsimp only
  rw [legendreEvenZero, sq_abs, mul_assoc ((-1 : ℝ)^j), mul_pow,
    pow_right_comm (-1 : ℝ) j 2, neg_one_sq, one_pow, one_mul]
  by_cases hj : j = 0
  · subst j
    simpa using And.intro (min_le_left (1:ℝ) (1 / π)) (le_max_left (1:ℝ) (3 / π))
  have hj1 : 1 ≤ j := by omega
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj1
  obtain ⟨hb, ht⟩ := wallisBounds j hj1
  have hlo : (2 * (j:ℝ) + 1) / 2 ≤ √(1 + 2 * j * (2 * j + 1)) :=
    Real.le_sqrt_of_sq_le (by nlinarith)
  have hhi : √(1 + 2 * (j:ℝ) * (2 * j + 1)) ≤ 3 * j :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  constructor
  · apply (min_le_right _ _).trans
    calc
      1 / π = (2 * (j:ℝ) + 1) / 2 * (2 / (π * (2 * j + 1))) := by field_simp
      _ ≤ _ := mul_le_mul hlo hb (by positivity) (Real.sqrt_nonneg _)
  · apply le_trans _ (le_max_right _ _)
    calc
      _ ≤ 3 * (j:ℝ) * (1 / (π * j)) :=
        mul_le_mul hhi ht (sq_nonneg _) (by positivity)
      _ = 3 / π := by field_simp

end JointExpansions.AN16
