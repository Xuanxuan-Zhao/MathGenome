import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Inclusions
import Mathlib.Basic.Real.Sign
import Mathlib.Analysis.Convex.Hull

open Set MeasureTheory FourVolumes.EQ02
noncomputable section
namespace Specs.FourVolumes.EQ02.D03_13

/-- Use volume (Lebesgue measure on Euclidean space). The formula itself
makes sense without any regularity restriction on the field. -/
def filippovValue {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasureSpace E] (b : E → E) (x : E) : Set E :=
  ⋂ r : ℝ, ⋂ (_ : 0 < r), ⋂ N : Set E, ⋂ (_ : volume N = 0),
    closure (convexHull ℝ (b '' (Metric.ball x r \ N)))

def filippovType := ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasureSpace E], (E → E) → E → Set E

def bothSidesType : Prop := ∀ r : ℝ, 0 < r →
    0 < volume (Metric.ball (0 : ℝ) r ∩ Iio 0) ∧
    0 < volume (Metric.ball (0 : ℝ) r ∩ Ioi 0)

def frictionValuesType : Prop :=
  ∀ (b : ℝ → ℝ), (∀ x, x ≠ 0 → b x = -Real.sign x) →
    filippovValue b 0 = Icc (-1) 1 ∧
    ∀ x, x ≠ 0 → filippovValue b x = {-Real.sign x}

def slidingType : Prop :=
  ∀ (b : ℝ → ℝ), (∀ x, x ≠ 0 → b x = -Real.sign x) → ∀ ξ : ℝ,
    let p := fun t : ℝ => Real.sign ξ * max (|ξ| - t) 0
    InclusionPath univ (filippovValue b) (Ici 0) p ∧ BasedAt (Ici 0) p 0 ξ ∧
    ∀ (I : Set ℝ) (x : ℝ → ℝ), InclusionPath univ (filippovValue b) I x →
      BasedAt I x 0 ξ → EqOn x p (I ∩ Ici 0)

end Specs.FourVolumes.EQ02.D03_13
