import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.HMorseUniform
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Geo05

open Filter Asymptotics
open scoped Asymptotics

private theorem eventually_affine_le_two_pow (a b : ℝ) :
    ∀ᶠ n : ℕ in atTop, a * (n : ℝ) + b ≤ (2 : ℝ) ^ n := by
  have linear : (fun n : ℕ => a * (n : ℝ)) =o[atTop] (fun n => (2 : ℝ) ^ n) :=
    (isLittleO_coe_const_pow_of_one_lt (R := ℝ) one_lt_two).const_mul_left a
  have constant : (fun _ : ℕ => b) =o[atTop] (fun n => (2 : ℝ) ^ n) := by
    apply isLittleO_const_left.mpr
    right
    change Tendsto (fun n : ℕ => ‖(2 : ℝ) ^ n‖) atTop atTop
    simpa only [Real.norm_eq_abs, abs_pow, abs_of_nonneg (show (0 : ℝ) ≤ 2 from zero_le_two)] using
      (tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 from one_lt_two))
  filter_upwards [(linear.add constant).def zero_lt_one] with n hn
  simp only [Real.norm_eq_abs, one_mul, abs_pow, abs_of_nonneg (show (0 : ℝ) ≤ 2 from zero_le_two)] at hn
  exact (le_abs_self _).trans hn

/-- Bounds the maximal distance appearing in the dyadic localization estimate. -/
theorem morseUniform : Specs.morseUniformType := by
  unfold Specs.morseUniformType
  intro δ L ε hδ hL hε
  let bound (k : ℕ) : ℝ := L + ε + ((k : ℝ) + 2) * δ
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  have hbound (k : ℕ) : 0 ≤ bound k := by
    unfold bound
    positivity
  have growth : ∀ᶠ n : ℕ in atTop, L * (6 * bound (n + 1) + 2 + ε) ≤ (2 : ℝ) ^ n := by
    have affine (n : ℕ) :
        L * (6 * bound (n + 1) + 2 + ε) =
          (6 * L * δ) * (n : ℝ) + L * (6 * (L + ε + 3 * δ) + 2 + ε) := by
      simp only [bound, Nat.cast_add, Nat.cast_one]
      ring
    simpa only [affine] using
      eventually_affine_le_two_pow (6 * L * δ) (L * (6 * (L + ε + 3 * δ) + 2 + ε))
  obtain ⟨N, hN⟩ := eventually_atTop.mp growth
  refine ⟨max (2 * δ + 1) (bound N), (hbound N).trans (le_max_right _ _), ?_⟩
  intro D _ hD
  rcases hD with small | dyadic
  · exact small.trans (le_max_left _ _)
  classical
  have powersUnbounded := tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 from one_lt_two)
  have existsIndex : ∃ k : ℕ, L * (6 * D + 2 + ε) ≤ (2 : ℝ) ^ k :=
    (powersUnbounded.eventually_ge_atTop (L * (6 * D + 2 + ε))).exists
  have hDk : D ≤ bound (Nat.find existsIndex) := dyadic _ (Nat.find_spec existsIndex)
  -- At a large minimal index, the estimate makes the preceding index admissible.
  have hkN : Nat.find existsIndex ≤ N := by
    by_contra! hlarge
    cases hk : Nat.find existsIndex with
    | zero => omega
    | succ n =>
      have hnN : N ≤ n := by omega
      have hthreshold : L * (6 * D + 2 + ε) ≤ (2 : ℝ) ^ n := by
        rw [hk] at hDk
        exact (mul_le_mul_of_nonneg_left (by linarith) hL₀).trans (hN n hnN)
      exact Nat.find_min existsIndex (by omega : n < Nat.find existsIndex) hthreshold
  have hmono : bound (Nat.find existsIndex) ≤ bound N := by
    unfold bound
    gcongr
  exact hDk.trans (hmono.trans (le_max_right _ _))

end Geo05
