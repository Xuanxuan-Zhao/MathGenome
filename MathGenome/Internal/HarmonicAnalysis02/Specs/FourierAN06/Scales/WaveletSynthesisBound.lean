import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Scales.WaveletCoefficients

/-! Uniform synthesis estimates for finite Meyer coefficient arrays. -/

open MeasureTheory
open scoped ENNReal NNReal

namespace Specs.FourierAN06.Scales

open Specs.AN06.Fourier
open _root_.FourierAN06.Meyer.Spec
  (BinaryType HomogeneousIndex InhomogeneousIndex EuclideanL2 LineFunctions TensorMultiresolution)

noncomputable section

variable {d : ℕ}

/-- The homogeneous finite sum before passage to the polynomial quotient. -/
def homogeneousFiniteSynthesis (U : BinaryType d → Schwartz d)
    (a : HomogeneousIndex d →₀ ℂ) : Schwartz d :=
  a.sum fun i c => c • homogeneousWavelet U i

/-- The finite sum of inhomogeneous detail and level-zero scaling tests. -/
def inhomogeneousFiniteSynthesis (U : BinaryType d → Schwartz d)
    (a : InhomogeneousIndex d →₀ ℂ) : Schwartz d :=
  a.sum fun i c => c • inhomogeneousWavelet U i

abbrev homogeneousFiniteSynthesisType := type_of% (@homogeneousFiniteSynthesis)
abbrev inhomogeneousFiniteSynthesisType := type_of% (@inhomogeneousFiniteSynthesis)

def homogeneousSynthesisBoundType : Prop :=
  ∀ {d : ℕ}, 0 < d →
    ∀ {φ ψ : SchwartzMap ℝ ℂ} {U : BinaryType d → Schwartz d}
      {V : ℤ → Submodule ℂ (EuclideanL2 d)}, TensorMultiresolution φ ψ U V →
    ∀ (r : HomogeneousResolution d) (s : ℝ) (p q : ℝ≥0∞),
      1 ≤ p → p < ∞ → 1 ≤ q → q < ∞ →
      ∃ C : ℝ≥0, ∀ a : HomogeneousIndex d →₀ ℂ,
        let T : PolynomialQuotient d :=
          Submodule.Quotient.mk ((homogeneousFiniteSynthesis U a : Schwartz d) :
            Tempered.Distribution d)
        homogeneousBesovNorm r s p q T ≤ C * homogeneousBesovCoefficientNorm s p q a ∧
        homogeneousTriebelLizorkinNorm r s p q T ≤
          C * homogeneousTriebelLizorkinCoefficientNorm s p q a

def inhomogeneousSynthesisBoundType : Prop :=
  ∀ {d : ℕ}, 0 < d →
    ∀ {φ ψ : SchwartzMap ℝ ℂ} {U : BinaryType d → Schwartz d}
      {V : ℤ → Submodule ℂ (EuclideanL2 d)}, LineFunctions φ ψ →
      TensorMultiresolution φ ψ U V →
    ∀ (r : InhomogeneousResolution d) (s : ℝ) (p q : ℝ≥0∞),
      1 ≤ p → p < ∞ → 1 ≤ q → q < ∞ →
      ∃ C : ℝ≥0, ∀ a : InhomogeneousIndex d →₀ ℂ,
        let T : Tempered.Distribution d := inhomogeneousFiniteSynthesis U a
        inhomogeneousBesovNorm r s p q T ≤ C * inhomogeneousBesovCoefficientNorm s p q a ∧
        inhomogeneousTriebelLizorkinNorm r s p q T ≤
          C * inhomogeneousTriebelLizorkinCoefficientNorm s p q a

end

end Specs.FourierAN06.Scales
