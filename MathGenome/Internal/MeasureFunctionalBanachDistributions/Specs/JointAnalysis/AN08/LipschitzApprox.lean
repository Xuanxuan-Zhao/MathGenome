import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Calculus.ContDiff.Basic

open MeasureTheory Filter
open scoped NNReal ContDiff Topology
namespace JointAnalysis.AN08
local notation:max "E" n:max => EuclideanSpace ℝ (Fin n)

def LipschitzApproxSpec : Prop :=
  ∀ {n : ℕ} {b : ℝ≥0} {f : E n → ℝ}, LipschitzWith b f →
    ∃ u : ℕ → E n → ℝ, (∀ j : ℕ,
      (∃ k : E n → ℝ, ContDiff ℝ ∞ k ∧ HasCompactSupport k ∧
        (∀ t, 0 ≤ k t) ∧ (∫ t, k t) = 1 ∧
        Function.support k ⊆ Metric.ball 0 (1 / ((j : ℝ) + 1)) ∧
        ∀ x, u j x = ∫ t, k t * max (-(j : ℝ)) (min j (f (x - t)))) ∧
      ContDiff ℝ 2 (u j) ∧ LipschitzWith b (u j) ∧
      (∃ C : ℝ, ∀ x, |u j x| ≤ C ∧ ‖fderiv ℝ (u j) x‖ ≤ C ∧
        ‖fderiv ℝ (fderiv ℝ (u j)) x‖ ≤ C) ∧
      (∀ x, |u j x - max (-(j : ℝ)) (min j (f x))| ≤ (b : ℝ) * (1 / ((j : ℝ) + 1))) ∧
      (∀ x, |u j x| ≤ |f 0| + (b : ℝ) * (‖x‖ + 1))) ∧
      ∀ x, Tendsto (fun j => u j x) atTop (𝓝 (f x))
end JointAnalysis.AN08
