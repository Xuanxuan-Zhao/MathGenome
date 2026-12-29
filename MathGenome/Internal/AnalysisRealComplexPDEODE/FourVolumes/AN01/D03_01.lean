import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN01.Series

open SingleVariableAnalysis Filter
open scoped Topology

namespace FourVolumes.AN01

/-- Ordinary sums at all interior radii with a finite left limit at one. -/
def RealAbelHasSum (a : ℕ → ℝ) (S : ℝ) : Prop :=
  ∃ A : ℝ → ℝ,
    (∀ r : ℝ, 0 < r → r < 1 → RealSeriesHasSum (fun n => a n * r ^ n) (A r)) ∧
    Tendsto A (𝓝[<] (1 : ℝ)) (𝓝 S)

/-- The radius remains real for complex coefficients. -/
def ComplexAbelHasSum (a : ℕ → ℂ) (S : ℂ) : Prop :=
  ∃ A : ℝ → ℂ,
    (∀ r : ℝ, 0 < r → r < 1 → ComplexSeriesHasSum (fun n => a n * (r : ℂ) ^ n) (A r)) ∧
    Tendsto A (𝓝[<] (1 : ℝ)) (𝓝 S)

theorem realSeriesCesaroMean_eq (a : ℕ → ℝ) (n : ℕ) :
    realSeriesCesaroMean a n =
      ((n : ℝ) + 1)⁻¹ * ∑ k ∈ Finset.range (n + 1), realPartialSum a k :=
  rfl

theorem realSeriesCesaroHasSum_iff (a : ℕ → ℝ) (S : ℝ) :
    RealSeriesCesaroHasSum a S ↔ Tendsto (realSeriesCesaroMean a) atTop (𝓝 S) :=
  realSequenceConverges_iff _ _

theorem complexSeriesCesaroMean_eq (a : ℕ → ℂ) (n : ℕ) :
    complexSeriesCesaroMean a n =
      ((n : ℂ) + 1)⁻¹ * ∑ k ∈ Finset.range (n + 1), complexPartialSum a k :=
  rfl

theorem complexSeriesCesaroHasSum_iff (a : ℕ → ℂ) (S : ℂ) :
    ComplexSeriesCesaroHasSum a S ↔ Tendsto (complexSeriesCesaroMean a) atTop (𝓝 S) :=
  complexSequenceConverges_iff _ _

end FourVolumes.AN01
