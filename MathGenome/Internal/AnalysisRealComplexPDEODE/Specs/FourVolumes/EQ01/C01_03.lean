import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.PhaseChart
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.MetricAdjoint

noncomputable section
namespace FourVolumes.EQ01.C01_03.Spec
open Spatial.Spec Symbols.Spec MetricAdjoint.Spec Matrix
open scoped ContDiff

def Composition : Prop :=
  ∀ {n N M R m k : ℕ} (Ω : Domain n)
    (A : Coefficients ℂ n M R m) (B : Coefficients ℂ n N M k),
    (∀ b i j, ContDiffOn ℝ ∞ (fun x => B x b i j) Ω) →
    ∃ C : Coefficients ℂ n N R (m+k), ∀ x ∈ Ω,
      (∀ u, Smooth Ω u → action C u x = action A (action B u) x) ∧
      ∀ ξ, principalSymbol C x ξ = principalSymbol A x ξ * principalSymbol B x ξ

/-- Constant matrix times the first coordinate derivative. -/
def first (D : Matrix (Fin 2) (Fin 2) ℂ) : Coefficients ℂ 1 2 2 1 :=
  fun _ a => if a.2.val = {0} then D else 0

def Cancellation : Prop :=
  let A := first (diagonal ![1,0])
  let B := first (diagonal ![0,1])
  (∀ x ξ, principalSymbol A x ξ * principalSymbol B x ξ = 0) ∧
    ∃ x ξ, principalSymbol A x ξ ≠ 0 ∧ principalSymbol B x ξ ≠ 0

def Statement : Prop :=
  PhaseChart.Spec.Phase ∧ PhaseChart.Spec.Chart ∧ Composition ∧ Cancellation ∧
    MetricAdjoint.Spec.Statement
end FourVolumes.EQ01.C01_03.Spec
