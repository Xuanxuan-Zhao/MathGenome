import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN01.VariationDefs

open scoped ENNReal

namespace FourVolumes.AN01

/-- Pointwise variation over strict finite partitions with both endpoints. -/
noncomputable abbrev variation (F : ℝ → ℝ) (u v : ℝ) : ℝ≥0∞ :=
  D11.Ch12.variation F u v

/-- Finiteness of interval variation. -/
abbrev BV (F : ℝ → ℝ) (a b : ℝ) : Prop := D11.Ch12.BV F a b

/-- Supremum over all endpoints and hence all finite increasing chains on the line. -/
noncomputable abbrev globalVariation (F : ℝ → ℝ) : ℝ≥0∞ :=
  D11.Ch12.globalVariation F

abbrev GloballyBV (F : ℝ → ℝ) : Prop := D11.Ch12.GloballyBV F

/-- At each point except the last, approach from the right within the interval. -/
def RightContinuousOn (F : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ x ∈ Set.Ico a b, ContinuousWithinAt F (Set.Ioc x b) x

/-- Left jump, used on (a,b] for a BV function on [a,b]. -/
noncomputable def jump (F : ℝ → ℝ) (x : ℝ) : ℝ := F x - Function.leftLim F x

@[simp] theorem variation_self (F : ℝ → ℝ) (a : ℝ) : variation F a a = 0 :=
  D11.Ch12.variation_self F a

/-- Both partition conventions give the same extended value, even for non-BV functions. -/
theorem variation_eq_totalVariation (F : ℝ → ℝ) {u v : ℝ} (huv : u ≤ v) :
    variation F u v = SingleVariableAnalysis.BV.totalVariation F u v :=
  (D11.Ch12.variation_eq_eVariationOn F u v).trans
    (SingleVariableAnalysis.BV.totalVariation_eq_eVariationOn F huv).symm

end FourVolumes.AN01
