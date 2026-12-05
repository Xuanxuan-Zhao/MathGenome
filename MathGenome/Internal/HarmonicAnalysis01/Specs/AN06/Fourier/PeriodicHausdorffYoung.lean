import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Fourier.Torus
import Mathlib.Basic.Real.ConjExponents
import Mathlib.MeasureTheory.Measure.Count

/-! The periodic Hausdorff–Young inequality in AN-06, Chapter 8. -/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace AN06.Fourier.PeriodicHausdorffYoungSpec

open TorusSpec

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- The negative-phase Fourier coefficients on the period-one torus are in
ℓ^{p'} for counting measure, with bound one for Haar probability measure. -/
def Bound : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∀ (p : ℝ≥0∞), 1 ≤ p → p ≤ 2 →
    ∀ (f : Torus 1 d → ℂ), MemLp f p (haar 1 d) →
      MemLp (coefficient 1 d f) (ENNReal.conjExponent p) Measure.count ∧
      eLpNorm (coefficient 1 d f) (ENNReal.conjExponent p) Measure.count ≤
        eLpNorm f p (haar 1 d)

/-- Every single Fourier character attains equality, with both norms one. -/
def Sharp : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∀ (p : ℝ≥0∞), 1 ≤ p → p ≤ 2 →
    ∀ k : Frequency d,
      MemLp (mode 1 d k) p (haar 1 d) ∧
      eLpNorm (mode 1 d k) p (haar 1 d) = 1 ∧
      eLpNorm (coefficient 1 d (mode 1 d k)) (ENNReal.conjExponent p) Measure.count = 1

end AN06.Fourier.PeriodicHausdorffYoungSpec
