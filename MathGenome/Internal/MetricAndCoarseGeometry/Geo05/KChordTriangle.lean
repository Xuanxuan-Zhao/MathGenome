import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KChord
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

namespace Geo05.KChordTriangle

open KChord

private theorem chord_nonneg (r s θ : ℝ) : 0 ≤ chord r s θ := by
  rw [chord_eq_sqrt]
  exact Real.sqrt_nonneg _

private theorem chord_comm (r s θ : ℝ) : chord r s θ = chord s r θ := by
  rw [chord_eq_sqrt, chord_eq_sqrt]
  congr 1
  ring

private theorem angle_le_of_chord_le {x y : ℝ} (hx : x ≤ Real.pi) (hy : 0 ≤ y)
    (h : chord 1 1 x ≤ chord 1 1 y) : x ≤ y := by
  by_contra! hlt
  have hcos := Real.cos_lt_cos_of_nonneg_of_le_pi hy hx hlt
  have hs := (sq_le_sq₀ (chord_nonneg 1 1 x) (chord_nonneg 1 1 y)).2 h
  rw [chord_sq 1 1 x zero_le_one zero_le_one,
    chord_sq 1 1 y zero_le_one zero_le_one] at hs
  linarith

/-- The distance from the first unit endpoint to the chord crossing, scaled
by the sum of the two sines. -/
private theorem chord_piece {x y r : ℝ} (hr : 0 ≤ r) (hx : 0 ≤ Real.sin x)
    (hs : 0 ≤ Real.sin x + Real.sin y)
    (hcross : r * (Real.sin x + Real.sin y) = Real.sin (x + y)) :
    chord 1 r x * (Real.sin x + Real.sin y) = Real.sin x * chord 1 1 (x + y) := by
  have hhorizontal :
      (r - Real.cos x) * (Real.sin x + Real.sin y) =
        Real.sin x * (Real.cos y - Real.cos x) := by
    rw [Real.sin_add] at hcross
    linear_combination hcross
  have hshort :
      chord 1 r x ^ 2 = (r - Real.cos x) ^ 2 + Real.sin x ^ 2 := by
    rw [chord_sq 1 r x zero_le_one hr]
    linear_combination -(Real.sin_sq_add_cos_sq x)
  have hlong :
      chord 1 1 (x + y) ^ 2 =
        (Real.cos y - Real.cos x) ^ 2 + (Real.sin x + Real.sin y) ^ 2 := by
    rw [chord_sq 1 1 (x + y) zero_le_one zero_le_one, Real.cos_add]
    linear_combination -(Real.sin_sq_add_cos_sq x) - (Real.sin_sq_add_cos_sq y)
  have hsq :
      (chord 1 r x * (Real.sin x + Real.sin y)) ^ 2 =
        (Real.sin x * chord 1 1 (x + y)) ^ 2 := by
    calc
      _ = ((r - Real.cos x) * (Real.sin x + Real.sin y)) ^ 2 +
          (Real.sin x * (Real.sin x + Real.sin y)) ^ 2 := by
            simp only [mul_pow, hshort]
            ring
      _ = _ := by
        rw [hhorizontal]
        simp only [mul_pow, hlong]
        ring
  have hp := sq_le_sq₀ (mul_nonneg (chord_nonneg 1 r x) hs)
    (mul_nonneg hx (chord_nonneg 1 1 (x + y)))
  have hq := sq_le_sq₀ (mul_nonneg hx (chord_nonneg 1 1 (x + y)))
    (mul_nonneg (chord_nonneg 1 r x) hs)
  exact le_antisymm (hp.mp hsq.le) (hq.mp hsq.ge)

/-- The radial triangle inequalities imply the triangle inequality for angles. -/
theorem angle_triangle (A B T : ℝ) (hA : A ∈ Set.Icc 0 Real.pi)
    (hB : B ∈ Set.Icc 0 Real.pi) (hT : T ∈ Set.Icc 0 Real.pi)
    (htriangle : ∀ r : ℝ, 0 ≤ r → chord 1 1 T ≤ chord 1 r A + chord r 1 B) :
    T ≤ A + B := by
  by_cases hpi : Real.pi ≤ A + B
  · exact hT.2.trans hpi
  have hsum : 0 ≤ A + B := add_nonneg hA.1 hB.1
  apply angle_le_of_chord_le hT.2 hsum
  by_cases hzero : A + B = 0
  · have hAz : A = 0 := by linarith [hA.1, hB.1]
    have hBz : B = 0 := by linarith [hA.1, hB.1]
    have hchord : chord 1 1 0 = 0 := by norm_num [chord_eq_sqrt]
    simpa only [hAz, hBz, hzero, hchord, add_zero] using htriangle 1 zero_le_one
  have hsmall := lt_of_not_ge hpi
  have hsinA := Real.sin_nonneg_of_nonneg_of_le_pi hA.1 hA.2
  have hsinB := Real.sin_nonneg_of_nonneg_of_le_pi hB.1 hB.2
  have hsinSum := Real.sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne hsum (Ne.symm hzero)) hsmall
  have hdenom : 0 < Real.sin A + Real.sin B := by
    by_contra! h
    have hAz : Real.sin A = 0 := by linarith
    have hBz : Real.sin B = 0 := by linarith
    rw [Real.sin_add, hAz, hBz] at hsinSum
    simp at hsinSum
  let r := Real.sin (A + B) / (Real.sin A + Real.sin B)
  have hr : 0 ≤ r := div_nonneg hsinSum.le hdenom.le
  have hcross : r * (Real.sin A + Real.sin B) = Real.sin (A + B) :=
    div_mul_cancel₀ _ hdenom.ne'
  have hpieceA := chord_piece hr hsinA hdenom.le hcross
  have hcross' : r * (Real.sin B + Real.sin A) = Real.sin (B + A) := by
    simpa only [add_comm] using hcross
  have hpieceB := chord_piece hr hsinB
    (add_nonneg hsinB hsinA) hcross'
  rw [chord_comm 1 r B, add_comm (Real.sin B) (Real.sin A), add_comm B A] at hpieceB
  have hpieces : chord 1 r A + chord r 1 B = chord 1 1 (A + B) := by
    apply (mul_right_inj' hdenom.ne').mp
    linear_combination hpieceA + hpieceB
  rw [← hpieces]
  exact htriangle r hr

end Geo05.KChordTriangle
