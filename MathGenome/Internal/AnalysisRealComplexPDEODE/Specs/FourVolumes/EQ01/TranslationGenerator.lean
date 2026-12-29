import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Evolution
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

noncomputable section
open MeasureTheory ExpandedFA.Semigroups
open scoped ContDiff
namespace FourVolumes.EQ01.TranslationGenerator.Spec

abbrev X := Lp ℝ 2 (volume : Measure ℝ)

def shift (t : ℝ) : X →ₗᵢ[ℝ] X :=
  Lp.compMeasurePreservingₗᵢ ℝ (fun s : ℝ => s + t)
    (measurePreserving_add_right (volume : Measure ℝ) t)

/-- The one-dimensional H¹ graph on the whole real line. -/
def WeakDerivative (f w : X) : Prop :=
  ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    (∫ s : ℝ, φ s * w s) = -(∫ s : ℝ, deriv φ s * f s)

def Statement : Prop :=
  (∀ t (f : X), (shift t f : ℝ → ℝ) =ᵐ[volume] fun s => f (s + t)) ∧
  (∀ f, shift 0 f = f) ∧
  (∀ t s f, shift (t + s) f = shift t (shift s f)) ∧
  (∀ f, Continuous (fun t => shift t f)) ∧
  ∃ S : C0Semigroup ℝ X, (∀ t f, S.operators t f = shift t f) ∧
    ∀ f w, (f, w) ∈ (Evolution.Expected.GeneratorValue S).graph ↔ WeakDerivative f w

end FourVolumes.EQ01.TranslationGenerator.Spec
