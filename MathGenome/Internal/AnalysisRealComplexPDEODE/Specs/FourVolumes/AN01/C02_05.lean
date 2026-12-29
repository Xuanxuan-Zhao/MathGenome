import MathGenome.SingleVariableAnalysis.NumericalSeries

open SingleVariableAnalysis

namespace Specs.FourVolumes.AN01

def seriesComparisonType : Prop :=
  ∀ (b c : ℕ → ℝ) (C : ℝ), 0 ≤ C →
    SequenceEventually (fun n => 0 ≤ b n) →
    SequenceEventually (fun n => 0 ≤ c n) →
    SequenceEventually (fun n => b n ≤ C * c n) →
    RealSeriesConverges c → RealSeriesConverges b

def pSeriesIffType : Prop :=
  ∀ p : ℝ, RealSeriesConverges (fun n : ℕ => ((n : ℝ) + 1) ^ (-p)) ↔ 1 < p

def positiveIndexRootType : Prop :=
  ∀ (n : ℕ) (x : ℝ), 0 ≤ x →
    nonnegativeRoot (n+1) x = x ^ (1 / (↑(n+1 : ℕ) : ℝ))

def realTestLimitsNonnegType : Prop :=
  ∀ a : ℕ → ℝ,
    0 ≤ sequenceLiminf (fun n => ‖a (n+1) / a n‖) ∧
    0 ≤ sequenceLimsup (fun n => ‖a (n+1) / a n‖) ∧
    0 ≤ sequenceLimsup (fun n => ‖a (n+1)‖ ^ (1 / (↑(n+1 : ℕ) : ℝ)))

def realRatioAbsoluteType : Prop :=
  ∀ a : ℕ → ℝ, SequenceEventually (fun n => a n ≠ 0) →
    sequenceLimsup (fun n => ‖a (n+1) / a n‖) < 1 →
    RealSeriesAbsolutelyConverges a

def realRatioDivergesType : Prop :=
  ∀ a : ℕ → ℝ, SequenceEventually (fun n => a n ≠ 0) →
    1 < sequenceLiminf (fun n => ‖a (n+1) / a n‖) →
    ¬ RealSeriesConverges a

def realRootAbsoluteType : Prop :=
  ∀ a : ℕ → ℝ,
    sequenceLimsup (fun n => ‖a (n+1)‖ ^ (1 / (↑(n+1 : ℕ) : ℝ))) < 1 →
    RealSeriesAbsolutelyConverges a

def realRootDivergesType : Prop :=
  ∀ a : ℕ → ℝ,
    1 < sequenceLimsup (fun n => ‖a (n+1)‖ ^ (1 / (↑(n+1 : ℕ) : ℝ))) →
    ¬ RealSeriesConverges a

def complexTestLimitsNonnegType : Prop :=
  ∀ a : ℕ → ℂ,
    0 ≤ sequenceLiminf (fun n => ‖a (n+1) / a n‖) ∧
    0 ≤ sequenceLimsup (fun n => ‖a (n+1) / a n‖) ∧
    0 ≤ sequenceLimsup (fun n => ‖a (n+1)‖ ^ (1 / (↑(n+1 : ℕ) : ℝ)))

def complexRatioAbsoluteType : Prop :=
  ∀ a : ℕ → ℂ, SequenceEventually (fun n => a n ≠ 0) →
    sequenceLimsup (fun n => ‖a (n+1) / a n‖) < 1 →
    ComplexSeriesAbsolutelyConverges a

def complexRatioDivergesType : Prop :=
  ∀ a : ℕ → ℂ, SequenceEventually (fun n => a n ≠ 0) →
    1 < sequenceLiminf (fun n => ‖a (n+1) / a n‖) →
    ¬ ComplexSeriesConverges a

def complexRootAbsoluteType : Prop :=
  ∀ a : ℕ → ℂ,
    sequenceLimsup (fun n => ‖a (n+1)‖ ^ (1 / (↑(n+1 : ℕ) : ℝ))) < 1 →
    ComplexSeriesAbsolutelyConverges a

def complexRootDivergesType : Prop :=
  ∀ a : ℕ → ℂ,
    1 < sequenceLimsup (fun n => ‖a (n+1)‖ ^ (1 / (↑(n+1 : ℕ) : ℝ))) →
    ¬ ComplexSeriesConverges a

end Specs.FourVolumes.AN01
