import Mathlib.Analysis.Matrix.Normed
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Linear
import Mathlib.Analysis.Calculus.ImplicitContDiff

open Filter Set MeasureTheory Matrix
open scoped Topology ContDiff Matrix.Norms.Operator
noncomputable section
namespace FourVolumes.EQ02.Eigenframe

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
abbrev Vec (n : ℕ) := Fin n → ℂ

def derivativeNorm {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (x : E) := ‖fderiv ℝ f x‖

/-- The columns of P are the prescribed eigenvectors. The diagonal condition
pairs each moving column with its original dual row. -/
def statement : Prop :=
  ∀ {n : ℕ} (A P : Mat n) (μ : Vec n), Function.Injective μ →
    (∀ j, Module.End.HasEigenvector (Matrix.toLin' A) (μ j) (P.col j)) →
    IsUnit P ∧ ∃ (S : Mat n → Mat n) (L : Mat n → Vec n) (C : ℝ),
      0 < C ∧ S 0 = P ∧ L 0 = μ ∧
      (∀ᶠ W in 𝓝 (0 : Mat n),
        ContDiffAt ℝ ∞ S W ∧ ContDiffAt ℝ ∞ L W ∧
        (A + W) * S W = S W * diagonal (L W) ∧
        diag (P⁻¹ * S W) = 1 ∧ IsUnit (S W) ∧
        ‖(S W)⁻¹‖ ≤ C ∧ derivativeNorm S W ≤ C ∧ derivativeNorm L W ≤ C) ∧
      ∀ (a : ℝ) (V : ℝ → Mat n), ContDiffOn ℝ 1 V (Ici a) →
        Tendsto V atTop (𝓝 0) →
        Tendsto (S ∘ V) atTop (𝓝 P) ∧ Tendsto (L ∘ V) atTop (𝓝 μ) ∧
        (∀ᶠ t in atTop, ContDiffAt ℝ 1 (S ∘ V) t ∧ ContDiffAt ℝ 1 (L ∘ V) t ∧
          IsUnit (S (V t)) ∧ ‖(S (V t))⁻¹‖ ≤ C ∧
          (A + V t) * S (V t) = S (V t) * diagonal (L (V t)) ∧
          ‖deriv (S ∘ V) t‖ ≤ C * ‖deriv V t‖)

end FourVolumes.EQ02.Eigenframe
