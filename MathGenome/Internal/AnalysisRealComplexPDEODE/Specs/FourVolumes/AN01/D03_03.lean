import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN01.D03_01

open SingleVariableAnalysis Filter
open scoped Topology

namespace Specs.FourVolumes.AN01

def realAbelEndpoint : Prop :=
  ∀ (a : ℕ → ℝ) (S : ℝ), RealSeriesHasSum a S →
    RealAbelHasSumValue a S

def realAbelNegativeEndpoint : Prop :=
  ∀ (a : ℕ → ℝ) (T : ℝ), RealSeriesHasSum (fun n => (-1 : ℝ) ^ n * a n) T →
    (∀ x : ℝ, -1 < x → x < 0 →
      RealSeriesAbsolutelyConverges (fun n => a n * x ^ n) ∧
      RealSeriesHasSum (fun n => a n * x ^ n) (∑' n, a n * x ^ n)) ∧
    Tendsto (fun x : ℝ => ∑' n, a n * x ^ n) (𝓝[>] (-1)) (𝓝 T)

def complexAbelEndpoint : Prop :=
  ∀ (a : ℕ → ℂ) (S : ℂ), ComplexSeriesHasSum a S →
    ComplexAbelHasSumValue a S

def complexAbelNegativeEndpoint : Prop :=
  ∀ (a : ℕ → ℂ) (T : ℂ), ComplexSeriesHasSum (fun n => (-1 : ℂ) ^ n * a n) T →
    (∀ x : ℝ, -1 < x → x < 0 →
      ComplexSeriesAbsolutelyConverges (fun n => a n * (x : ℂ) ^ n) ∧
      ComplexSeriesHasSum (fun n => a n * (x : ℂ) ^ n) (∑' n, a n * (x : ℂ) ^ n)) ∧
    Tendsto (fun x : ℝ => ∑' n, a n * (x : ℂ) ^ n) (𝓝[>] (-1)) (𝓝 T)

end Specs.FourVolumes.AN01
