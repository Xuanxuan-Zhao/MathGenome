import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Defs

open Metric Set
open scoped ContDiff
namespace JointExpansions.AN15

def UniformInverseSpec : Prop :=
  ∀ {d : ℕ} {ι : Type} {b : ℝ}, 0 < b →
  let E := EuclideanSpace ℝ (Fin d)
  ∀ Y : ι → E → E, (∀ i, Y i 0 = 0) →
  (∀ i x, x ∈ closedBall (0 : E) b → ContDiffAt ℝ ∞ (Y i) x) →
  (∀ i x, x ∈ closedBall (0 : E) b →
    ‖fderiv ℝ (Y i) x - ContinuousLinearMap.id ℝ E‖ ≤ 1/2) →
  (∀ i, InjOn (Y i) (closedBall 0 b)) ∧
  ∃ Z : ι → E → E,
    (∀ i y, y ∈ ball (0 : E) (b/2) →
      Z i y ∈ ball (0 : E) b ∧ Y i (Z i y) = y ∧
      ContDiffAt ℝ ∞ (Z i) y ∧ ‖fderiv ℝ (Z i) y‖ ≤ 2) ∧
    ((∀ n : ℕ, 0 < n → ∃ C : ℝ, ∀ i x, x ∈ closedBall (0 : E) b →
      ‖iteratedFDeriv ℝ n (Y i) x‖ ≤ C) →
     ∀ n : ℕ, ∃ C : ℝ, ∀ i y, y ∈ ball (0 : E) (b/2) →
      ‖iteratedFDeriv ℝ n (Z i) y‖ ≤ C)
end JointExpansions.AN15
