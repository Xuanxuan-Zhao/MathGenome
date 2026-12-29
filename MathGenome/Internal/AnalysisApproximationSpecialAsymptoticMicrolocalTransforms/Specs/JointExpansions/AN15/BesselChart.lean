import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.D01_FOLD
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

open Filter Asymptotics
open scoped Topology ComplexConjugate
noncomputable section
namespace Specs.JointExpansions.AN15

def besselPhase (p : ℂ × ℂ) : ℂ := p.1 - (1 + p.2) * Complex.sin p.1
def besselScale : ℝ := (2 : ℝ) ^ (1 / 3 : ℝ)
def inverseJacobian (X : ℂ × ℂ → ℂ) (p : ℂ × ℂ) : ℂ :=
  deriv (fun u => X (u,p.2)) p.1

def besselChartType : Prop :=
  ∃ (A ζ g : ℂ → ℂ) (t X : ℂ × ℂ → ℂ),
    normalizedFoldChart besselPhase (besselScale : ℂ)⁻¹ A ζ t X ∧
    (∀ᶠ s in 𝓝 0, A s = 0) ∧
    HasDerivAt ζ (besselScale : ℂ) 0 ∧
    (fun s => ζ s - (besselScale : ℂ) * s) =O[𝓝 (0 : ℂ)] (fun s => s^2) ∧
    AnalyticAt ℂ g 0 ∧ (∀ᶠ s in 𝓝 0, g (ζ s) = s) ∧
    (∀ᶠ u in 𝓝 0, ζ (g u) = u) ∧
    (∀ᶠ s in 𝓝 0, conj s = s → conj (ζ s) = ζ s) ∧
    (∀ᶠ p : ℂ × ℂ in 𝓝 (0,0), t (-p.1,p.2) = -t p ∧ X (-p.1,p.2) = -X p) ∧
    AnalyticAt ℂ (inverseJacobian X) (0,0) ∧
    inverseJacobian X (0,0) = besselScale ∧
    (∀ᶠ p : ℂ × ℂ in 𝓝 (0,0), inverseJacobian X (-p.1,p.2) = inverseJacobian X p) ∧
    ∀ᶠ p : ℂ × ℂ in 𝓝 (0,0), conj p.1 = p.1 → conj p.2 = p.2 →
      conj (t p) = t p ∧ conj (X p) = X p ∧
      conj (inverseJacobian X p) = inverseJacobian X p ∧ 0 < (inverseJacobian X p).re

end Specs.JointExpansions.AN15
