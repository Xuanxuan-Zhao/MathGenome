import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN01.Series

open SingleVariableAnalysis Filter
open scoped Topology

namespace Specs.FourVolumes.AN01

def realSeriesCesaroMean_eq : Prop :=
  ∀ (a : ℕ → ℝ) (n : ℕ),
    realSeriesCesaroMean a n =
      ((n : ℝ) + 1)⁻¹ * ∑ k ∈ Finset.range (n + 1), realPartialSum a k

def realSeriesCesaroHasSum_iff : Prop :=
  ∀ (a : ℕ → ℝ) (S : ℝ),
    RealSeriesCesaroHasSum a S ↔ Tendsto (realSeriesCesaroMean a) atTop (𝓝 S)

def RealAbelHasSumType : Type := (ℕ → ℝ) → ℝ → Prop

def RealAbelHasSumValue (a : ℕ → ℝ) (S : ℝ) : Prop :=
  ∃ A : ℝ → ℝ,
    (∀ r : ℝ, 0 < r → r < 1 → RealSeriesHasSum (fun n => a n * r ^ n) (A r)) ∧
    Tendsto A (𝓝[<] (1 : ℝ)) (𝓝 S)

def complexSeriesCesaroMean_eq : Prop :=
  ∀ (a : ℕ → ℂ) (n : ℕ),
    complexSeriesCesaroMean a n =
      ((n : ℂ) + 1)⁻¹ * ∑ k ∈ Finset.range (n + 1), complexPartialSum a k

def complexSeriesCesaroHasSum_iff : Prop :=
  ∀ (a : ℕ → ℂ) (S : ℂ),
    ComplexSeriesCesaroHasSum a S ↔ Tendsto (complexSeriesCesaroMean a) atTop (𝓝 S)

def ComplexAbelHasSumType : Type := (ℕ → ℂ) → ℂ → Prop

def ComplexAbelHasSumValue (a : ℕ → ℂ) (S : ℂ) : Prop :=
  ∃ A : ℝ → ℂ,
    (∀ r : ℝ, 0 < r → r < 1 → ComplexSeriesHasSum (fun n => a n * (r : ℂ) ^ n) (A r)) ∧
    Tendsto A (𝓝[<] (1 : ℝ)) (𝓝 S)

end Specs.FourVolumes.AN01
