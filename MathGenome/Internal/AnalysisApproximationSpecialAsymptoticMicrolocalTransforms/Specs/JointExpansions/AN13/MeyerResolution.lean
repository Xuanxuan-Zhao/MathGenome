import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Scales.DyadicNorms
import Mathlib.Analysis.Fourier.LpSpace

open MeasureTheory Specs.AN06.Fourier Specs.FourierAN06.Scales
open scoped ENNReal FourierTransform ComplexConjugate

noncomputable section
namespace Specs.JointExpansions.AN13

/-- Inverse Fourier integral after the real dyadic multiplier.
At level k+1 the dilations in dyadicSymbol are 1/2^(k+1) and 1/2^k. -/
def delta {d : ℕ} (c : DyadicCutoff d) (j : ℕ) (f : Specs.AN06.Fourier.L2 d)
    (x : Euclidean d) : ℂ :=
  ∫ ξ, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (dot x ξ : ℝ)) *
    (Specs.AN06.FunctionSpaces.dyadicSymbol c j ξ : ℂ) * (𝓕 f) ξ

def meyerResolutionType : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → ∀ χ : Euclidean d → ℝ,
    ContDiff ℝ (↑(⊤ : ℕ∞)) χ → Function.Even χ →
    (∀ ξ, ‖ξ‖ ≤ 1 → χ ξ = 1) → (∀ ξ, 2 ≤ ‖ξ‖ → χ ξ = 0) →
    ∃ (c : DyadicCutoff d) (r : InhomogeneousResolution d),
      c.toFun = χ ∧ r.low = canonicalLow c ∧ r.annular = canonicalAnnular c ∧
      (∀ (f : Specs.AN06.Fourier.L2 d) (j : ℕ),
        inhomogeneousBlockFun r j (Lp.toTemperedDistribution f) = delta c j f) ∧
      (∀ (f : Specs.AN06.Fourier.L2 d) (s : ℝ) (τ : ℝ≥0∞), 1 ≤ τ → τ < 2 →
        inhomogeneousBesovNorm r s τ τ (Lp.toTemperedDistribution f) =
          eLpNorm (fun j : ℕ => ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * s)) *
            eLpNorm (delta c j f) τ volume) τ Measure.count) ∧
      (∀ f : Lp ℝ 2 (volume : Measure (Euclidean d)),
        let F := Complex.ofRealCLM.compLp f
        (∀ᵐ x ∂volume, F x = (f x : ℂ)) ∧
        𝓕 (Lp.toTemperedDistribution F) = Lp.toTemperedDistribution (𝓕 F) ∧
        ∀ j x, conj (delta c j F x) = delta c j F x)

end Specs.JointExpansions.AN13
