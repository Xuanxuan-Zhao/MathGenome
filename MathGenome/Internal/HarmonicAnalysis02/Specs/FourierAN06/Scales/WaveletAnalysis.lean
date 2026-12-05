import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Scales.WaveletCoefficients

/-! The analysis bounds in AN06-D04-12. -/

noncomputable section

open scoped ENNReal NNReal

namespace Specs.FourierAN06.Scales

open Specs.AN06.Fourier
open _root_.FourierAN06.Meyer.Spec
  (BinaryType EuclideanL2 LineFunctions TensorMultiresolution)

def homogeneousWaveletBesovAnalysisType : Prop :=
  ∀ {d : ℕ} {φ ψ : SchwartzMap ℝ ℂ} {U : BinaryType d → Schwartz d}
    {V : ℤ → Submodule ℂ (EuclideanL2 d)} (hd : 0 < d) (h : TensorMultiresolution φ ψ U V)
    (r : HomogeneousResolution d) (s : ℝ) (p q : ℝ≥0∞),
    1 ≤ p → p < ∞ → 1 ≤ q → q < ∞ →
    ∃ A : ℝ≥0, 0 < A ∧
      ∀ T : PolynomialQuotient d, homogeneousBesovNorm r s p q T < ∞ →
        homogeneousBesovCoefficientNorm s p q (homogeneousCoefficients h T) ≤
          (A : ℝ≥0∞) * homogeneousBesovNorm r s p q T

def homogeneousWaveletTriebelLizorkinAnalysisType : Prop :=
  ∀ {d : ℕ} {φ ψ : SchwartzMap ℝ ℂ} {U : BinaryType d → Schwartz d}
    {V : ℤ → Submodule ℂ (EuclideanL2 d)} (hd : 0 < d) (h : TensorMultiresolution φ ψ U V)
    (r : HomogeneousResolution d) (s : ℝ) (p q : ℝ≥0∞),
    1 ≤ p → p < ∞ → 1 ≤ q → q < ∞ →
    ∃ A : ℝ≥0, 0 < A ∧
      ∀ T : PolynomialQuotient d, homogeneousTriebelLizorkinNorm r s p q T < ∞ →
        homogeneousTriebelLizorkinCoefficientNorm s p q (homogeneousCoefficients h T) ≤
          (A : ℝ≥0∞) * homogeneousTriebelLizorkinNorm r s p q T

def inhomogeneousWaveletBesovAnalysisType : Prop :=
  ∀ {d : ℕ} {φ ψ : SchwartzMap ℝ ℂ} {U : BinaryType d → Schwartz d}
    {V : ℤ → Submodule ℂ (EuclideanL2 d)} (hd : 0 < d), LineFunctions φ ψ → TensorMultiresolution φ ψ U V →
    ∀ (r : InhomogeneousResolution d) (s : ℝ) (p q : ℝ≥0∞),
      1 ≤ p → p < ∞ → 1 ≤ q → q < ∞ →
      ∃ A : ℝ≥0, 0 < A ∧
        ∀ T : Tempered.Distribution d, inhomogeneousBesovNorm r s p q T < ∞ →
          inhomogeneousBesovCoefficientNorm s p q (inhomogeneousCoefficients U T) ≤
            (A : ℝ≥0∞) * inhomogeneousBesovNorm r s p q T

def inhomogeneousWaveletTriebelLizorkinAnalysisType : Prop :=
  ∀ {d : ℕ} {φ ψ : SchwartzMap ℝ ℂ} {U : BinaryType d → Schwartz d}
    {V : ℤ → Submodule ℂ (EuclideanL2 d)} (hd : 0 < d), LineFunctions φ ψ → TensorMultiresolution φ ψ U V →
    ∀ (r : InhomogeneousResolution d) (s : ℝ) (p q : ℝ≥0∞),
      1 ≤ p → p < ∞ → 1 ≤ q → q < ∞ →
      ∃ A : ℝ≥0, 0 < A ∧
        ∀ T : Tempered.Distribution d, inhomogeneousTriebelLizorkinNorm r s p q T < ∞ →
          inhomogeneousTriebelLizorkinCoefficientNorm s p q (inhomogeneousCoefficients U T) ≤
            (A : ℝ≥0∞) * inhomogeneousTriebelLizorkinNorm r s p q T

end Specs.FourierAN06.Scales
