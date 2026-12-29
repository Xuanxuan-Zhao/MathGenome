import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.CoefficientMass

open MeasureTheory TopologicalSpace Filter
open scoped ENNReal
namespace FourVolumes.AN05.Expected

/-- Local bounds are uniform in the sequence index on every compact inside Ω. -/
def traceCompactness : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ {Ω : Opens (Cn n)} {p : ℕ}
    (T : ℕ → Current Ω) (τ : ℕ → Measure (Cn n)),
    (∀ i, PositiveCurrent p (T i)) → (∀ i, IsTraceMeasure p (T i) (τ i)) →
    (∀ K, IsCompact K → K ⊆ (Ω : Set _) → ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ i, τ i K ≤ C) →
    ∃ (s : ℕ → ℕ) (S : Current Ω), StrictMono s ∧ PositiveCurrent p S ∧
      weakCurrentLimit (T ∘ s) atTop S

def traceControlsPositiveCurrent : Prop :=
  coefficientMass ∧ zeroOfZeroTrace ∧ traceCompactness

end FourVolumes.AN05.Expected
