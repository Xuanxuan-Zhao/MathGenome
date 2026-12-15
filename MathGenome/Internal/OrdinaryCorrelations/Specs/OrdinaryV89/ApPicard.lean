import Mathlib.Analysis.ODE.PicardLindelof

open Set Metric
open scoped ContDiff

namespace OrdinaryV89.ApPicard

/-- Local parameter-dependent Picard iteration in real normed coordinates. On a finite
coordinate space with the sup norm the working closed ball is a closed coordinate box.
The ambient set can in particular be any prescribed box with the base initial point
in its interior. All the time and iteration estimates are uniform in the parameter. -/
def statement : Prop :=
  ∀ {E P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup P] [NormedSpace ℝ P],
  ∀ (f : E × P → E) (x₀ : P → E) (u₀ : P) (K : Set E),
    ContDiffAt ℝ ∞ f (x₀ u₀, u₀) →
    ContDiffAt ℝ ∞ x₀ u₀ →
    x₀ u₀ ∈ interior K →
    ∃ r ρ T δ L M C : ℝ,
      0 < r ∧ 0 < ρ ∧ 0 < T ∧ 0 < δ ∧ 0 ≤ L ∧ 0 ≤ M ∧ 0 ≤ C ∧
      let B := closedBall (x₀ u₀) r
      let U := ball u₀ ρ
      let I := Icc (-T) T
      B ⊆ K ∧ T * L ≤ 1 / 2 ∧ T * M < δ ∧
      (∀ u ∈ U, closedBall (x₀ u) δ ⊆ B) ∧
      (∀ u ∈ U, ∀ y ∈ B,
        ‖f (y, u)‖ ≤ M ∧ ‖fderiv ℝ (fun z ↦ f (z, u)) y‖ ≤ L) ∧
      ∃ x : P → ℝ → E, ∃ a : ℕ → P → ℝ → E,
        (∀ u ∈ U, ContinuousOn (x u) I ∧ MapsTo (x u) I B ∧
          ∀ t ∈ I, x u t = x₀ u + ∫ v in (0 : ℝ)..t, f (x u v, u)) ∧
        (∀ u ∈ U, ∀ n, ContinuousOn (a n u) I ∧ MapsTo (a n u) I B) ∧
        (∀ u ∈ U, ∀ t ∈ I, a 0 u t = x₀ u) ∧
        (∀ u ∈ U, ∀ n, ∀ t ∈ I,
          a (n + 1) u t = x₀ u + ∫ v in (0 : ℝ)..t, f (a n u v, u)) ∧
        (∀ u ∈ U, ∀ n, ∀ t ∈ I,
          dist (a (n + 1) u t) (a n u t) ≤ T * M * (1 / 2 : ℝ) ^ n ∧
          dist (a n u t) (x u t) ≤ 2 * (T * M) * (1 / 2 : ℝ) ^ n) ∧
        (∀ u ∈ U, ∀ y : ℝ → E, ContinuousOn y I → MapsTo y I B →
          (∀ t ∈ I, y t = x₀ u + ∫ v in (0 : ℝ)..t, f (y v, u)) →
          EqOn y (x u) I) ∧
        (∀ u ∈ U, ∀ w ∈ U, ∀ t ∈ I, dist (x u t) (x w t) ≤ C * dist u w)

end OrdinaryV89.ApPicard
