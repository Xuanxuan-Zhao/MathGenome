import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.PositiveMeasure
import Mathlib.Topology.Semicontinuity.Basic

open MeasureTheory TopologicalSpace Filter Topology
namespace FourVolumes.AN05.Expected

/-- Order on weak limits by nonnegative smooth tests. A finer nontrivial
filter includes every subsequence and also allows general cluster limits. -/
def weightedUpper : Prop :=
  ∀ {n : ℕ} {U : Opens (Cn n)} (ν : ℕ → Measure U) (μ : Measure U)
    [∀ k, IsLocallyFiniteMeasure (ν k)] [IsLocallyFiniteMeasure μ],
    (∀ φ : SmoothTest U ℝ, Tendsto (fun k => ∫ x : U, φ x ∂ν k)
      atTop (𝓝 (∫ x : U, φ x ∂μ))) →
    ∀ (b : ℕ → U → ℝ) (a : U → ℝ),
    (∀ k, UpperSemicontinuous (b k)) → Antitone b →
    (∀ x, Tendsto (fun k => b k x) atTop (𝓝 (a x))) →
    (∀ K : Set U, IsCompact K → ∃ C : ℝ, ∀ k, ∀ x ∈ K, |b k x| ≤ C) →
    ∀ (l : Filter ℕ) [l.NeBot], l ≤ atTop →
    ∀ L : SmoothTest U ℝ → ℝ,
    (∀ φ, Tendsto (fun k => ∫ x : U, φ x * b k x ∂ν k) l (𝓝 (L φ))) →
    ∀ φ : SmoothTest U ℝ, (∀ x : U, 0 ≤ φ x) →
      L φ ≤ ∫ x : U, φ x * a x ∂μ

end FourVolumes.AN05.Expected
