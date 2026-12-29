import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.TranslationGenerator
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

noncomputable section
open Set MeasureTheory ExpandedFA.Semigroups
open scoped NNReal ContDiff
namespace FourVolumes.EQ01.D02_07.Spec
open TranslationGenerator.Spec Evolution.Expected

def Statement : Prop :=
  ∃ (S : C0Semigroup ℝ X) (y : X) (f : ℝ → X),
    (∀ t x, S.operators t x = shift t x) ∧
    (⇑y =ᵐ[volume] (Icc (0 : ℝ) 1).indicator (fun _ => (1 : ℝ))) ∧
    (∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      -(∫ s : ℝ, deriv φ s * y s) = φ 0 - φ 1) ∧
    (¬ ∃ w, WeakDerivative y w) ∧
    (∀ t, f t = shift t y) ∧ Continuous f ∧
    (∀ t : ℝ, 0 ≤ t → mildSolutionValue S 0 f t = t • shift t y) ∧
    (∀ t : ℝ, 0 < t → t • shift t y ∉ (GeneratorValue S).domain) ∧
    ∀ b : ℝ≥0, 0 < (b : ℝ) → ¬ ∃ u, IsClassicalSolutionValue S b 0 f u

end FourVolumes.EQ01.D02_07.Spec
