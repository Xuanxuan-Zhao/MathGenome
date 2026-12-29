import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN01.Series

open SingleVariableAnalysis Filter
open scoped Topology

namespace Specs.FourVolumes.AN01

def abelUnitEndpoint : Prop :=
  ∀ (a : ℕ → ℝ) (S : ℝ), RealSeriesHasSum a S →
    (∀ t : ℝ, 0 ≤ t → t < 1 →
      RealSeriesAbsolutelyConverges (fun n => a n * t ^ n) ∧
      RealSeriesHasSum (fun n => a n * t ^ n) (∑' n, a n * t ^ n)) ∧
    Tendsto (fun t : ℝ => ∑' n, a n * t ^ n) (𝓝[<] 1) (𝓝 S)

def abelLeftEndpoint : Prop :=
  ∀ (a : ℕ → ℝ) (R S : ℝ), 0 < R →
    RealSeriesHasSum (fun n => a n * (-R) ^ n) S →
    (∀ x : ℝ, -R < x → x ≤ 0 →
      RealSeriesAbsolutelyConverges (fun n => a n * x ^ n) ∧
      RealSeriesHasSum (fun n => a n * x ^ n) (∑' n, a n * x ^ n)) ∧
    Tendsto (fun x : ℝ => ∑' n, a n * x ^ n) (𝓝[>] (-R)) (𝓝 S)

end Specs.FourVolumes.AN01
