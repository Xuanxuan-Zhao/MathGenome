import MathGenome.SingleVariableAnalysis.NumericalSeries

open SingleVariableAnalysis

namespace Specs.FourVolumes.AN01

def realAbsolute_iff_summable_norm : Prop :=
  ∀ (a : ℕ → ℝ), RealSeriesAbsolutelyConverges a ↔ Summable (fun n => ‖a n‖)

def realSeriesHasSum_iff_hasSum_of_absolute : Prop :=
  ∀ (a : ℕ → ℝ) (S : ℝ), RealSeriesAbsolutelyConverges a →
    (RealSeriesHasSum a S ↔ HasSum a S)

def realSeriesHasSum_iff_tsum_eq_of_absolute : Prop :=
  ∀ (a : ℕ → ℝ) (S : ℝ), RealSeriesAbsolutelyConverges a →
    (RealSeriesHasSum a S ↔ (∑' n, a n) = S)

def complexAbsolute_iff_summable_norm : Prop :=
  ∀ (a : ℕ → ℂ), ComplexSeriesAbsolutelyConverges a ↔ Summable (fun n => ‖a n‖)

def complexSeriesHasSum_iff_hasSum_of_absolute : Prop :=
  ∀ (a : ℕ → ℂ) (S : ℂ), ComplexSeriesAbsolutelyConverges a →
    (ComplexSeriesHasSum a S ↔ HasSum a S)

def complexSeriesHasSum_iff_tsum_eq_of_absolute : Prop :=
  ∀ (a : ℕ → ℂ) (S : ℂ), ComplexSeriesAbsolutelyConverges a →
    (ComplexSeriesHasSum a S ↔ (∑' n, a n) = S)

end Specs.FourVolumes.AN01
