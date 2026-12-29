import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.LewyMean
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.FlatData
import Mathlib.Analysis.Analytic.Basic

open scoped ContDiff
open Filter Topology
namespace FourVolumes.EQ01.D01_09
open LewyMean

def Spec.obstruction : Prop :=
  ∀ (ψ : ℝ → ℝ) (z₀ : ℝ), ContDiffAt ℝ ∞ ψ z₀ → ¬ AnalyticAt ℝ ψ z₀ →
    ¬ ∃ u : E → ℂ, ContDiffAt ℝ 1 u (xyz 0 0 z₀) ∧
      ∀ᶠ q in 𝓝 (xyz 0 0 z₀), L u q = Complex.ofReal (deriv ψ (q 2))

def Spec.exampleSource : Prop :=
  ∀ z₀ : ℝ, let ψ := fun z => flatData (z - z₀);
    ContDiff ℝ ∞ ψ ∧ ¬ AnalyticAt ℝ ψ z₀ ∧
      ¬ ∃ u : E → ℂ, ContDiffAt ℝ 1 u (xyz 0 0 z₀) ∧
        ∀ᶠ q in 𝓝 (xyz 0 0 z₀), L u q = Complex.ofReal (deriv ψ (q 2))

end FourVolumes.EQ01.D01_09
