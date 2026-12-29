import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.BesselChart
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

open Filter
open scoped Topology ComplexConjugate
noncomputable section
namespace Specs.JointExpansions.AN14
open AN15

/-- The action formulas hold for the same normalized chart as the amplitude.
The three-halves powers are written as cubes of positive square roots. -/
def besselActionType : Prop :=
  ∀ (A ζ : ℂ → ℂ) (t X : ℂ × ℂ → ℂ),
    normalizedFoldChart besselPhase (besselScale : ℂ)⁻¹ A ζ t X →
    (∀ᶠ s in 𝓝 0, A s = 0) →
    HasDerivAt ζ (besselScale : ℂ) 0 →
    (∀ᶠ s in 𝓝 0, conj s = s → conj (ζ s) = ζ s) →
    (∀ᶠ p : ℂ × ℂ in 𝓝 (0,0), t (-p.1,p.2) = -t p) →
    let Z := fun z : ℝ => (ζ ↑(z-1)).re
    Z 1 = 0 ∧ HasDerivAt Z besselScale 1 ∧
    ∃ δ : ℝ, 0 < δ ∧ ∀ z : ℝ, |z-1| < 2*δ →
      AnalyticAt ℝ Z z ∧ ζ ↑(z-1) = ↑(Z z) ∧
      (1 < z → 0 < Z z ∧
        t (↑(Real.arccos (1/z)), ↑(z-1)) = ↑(Real.sqrt (Z z)) ∧
        2/3 * Real.sqrt (Z z)^3 = Real.sqrt (z^2-1) - Real.arccos (1/z)) ∧
      (z < 1 → Z z < 0 ∧
        t (Complex.I * ↑(Real.arcosh (1/z)), ↑(z-1)) = Complex.I * ↑(Real.sqrt (-Z z)) ∧
        2/3 * Real.sqrt (-Z z)^3 = Real.arcosh (1/z) - Real.sqrt (1-z^2))

end Specs.JointExpansions.AN14
