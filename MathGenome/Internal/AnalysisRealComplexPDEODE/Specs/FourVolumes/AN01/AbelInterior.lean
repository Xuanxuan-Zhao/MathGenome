import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN01.D03_01

open SingleVariableAnalysis Filter
open scoped Topology

namespace Specs.FourVolumes.AN01

def realAbelInterior : Prop :=
  ∀ (a : ℕ → ℝ) (A : ℝ → ℝ),
    (∀ r : ℝ, 0 < r → r < 1 → RealSeriesHasSum (fun n => a n * r ^ n) (A r)) →
    ∀ r : ℝ, 0 < r → r < 1 →
      RealSeriesAbsolutelyConverges (fun n => a n * r ^ n) ∧ HasSum (fun n => a n * r ^ n) (A r)

def realAbelHasSum_iff_tendsto_tsum : Prop :=
  ∀ (a : ℕ → ℝ) (A : ℝ → ℝ),
    (∀ r : ℝ, 0 < r → r < 1 → RealSeriesHasSum (fun n => a n * r ^ n) (A r)) →
    ∀ S : ℝ, RealAbelHasSumValue a S ↔
      Tendsto (fun r : ℝ => ∑' n, a n * r ^ n) (𝓝[<] (1 : ℝ)) (𝓝 S)

def complexAbelInterior : Prop :=
  ∀ (a : ℕ → ℂ) (A : ℝ → ℂ),
    (∀ r : ℝ, 0 < r → r < 1 → ComplexSeriesHasSum (fun n => a n * (r : ℂ) ^ n) (A r)) →
    ∀ r : ℝ, 0 < r → r < 1 →
      ComplexSeriesAbsolutelyConverges (fun n => a n * (r : ℂ) ^ n) ∧ HasSum (fun n => a n * (r : ℂ) ^ n) (A r)

def complexAbelHasSum_iff_tendsto_tsum : Prop :=
  ∀ (a : ℕ → ℂ) (A : ℝ → ℂ),
    (∀ r : ℝ, 0 < r → r < 1 → ComplexSeriesHasSum (fun n => a n * (r : ℂ) ^ n) (A r)) →
    ∀ S : ℂ, ComplexAbelHasSumValue a S ↔
      Tendsto (fun r : ℝ => ∑' n, a n * (r : ℂ) ^ n) (𝓝[<] (1 : ℝ)) (𝓝 S)

end Specs.FourVolumes.AN01
