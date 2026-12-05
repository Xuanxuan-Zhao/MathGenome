import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Scales.WaveletCoefficients

/-! Norm equivalence and unconditional synthesis in AN06-D04-12. -/

open Filter
open scoped ENNReal NNReal Topology BigOperators

namespace Specs.FourierAN06.Scales

open Specs.AN06.Fourier
open _root_.FourierAN06.Meyer.Spec
  (BinaryType HomogeneousIndex InhomogeneousIndex EuclideanL2 LineFunctions TensorMultiresolution)

noncomputable section

open Classical in
/-- Analysis and synthesis in one scale. The limit is measured in the given dyadic norm
along the net of all finite subsets of the basis index. -/
def WaveletNormCharacterization {ι X : Type*} [AddCommGroup X] [Module ℂ X]
    (N : X → ℝ≥0∞) (C : (ι → ℂ) → ℝ≥0∞) (coeff : X → ι → ℂ) (wavelet : ι → X) :
    Prop :=
  ∃ A B : ℝ≥0, 0 < A ∧ 0 < B ∧
    (∀ T, C (coeff T) ≤ A * N T ∧ N T ≤ B * C (coeff T)) ∧
    (∀ T, N T < ∞ →
      Tendsto (fun t : Finset ι => N ((∑ i ∈ t, coeff T i • wavelet i) - T)) atTop (𝓝 0)) ∧
    (∀ a, C a < ∞ →
      Tendsto (fun t : Finset ι => C (fun i => if i ∈ t then 0 else a i)) atTop (𝓝 0) ∧
      (∀ t : Finset ι, N (∑ i ∈ t, a i • wavelet i) < ∞) ∧
      ∃ T, N T < ∞ ∧ N T ≤ B * C a ∧ coeff T = a ∧
        Tendsto (fun t : Finset ι => N ((∑ i ∈ t, a i • wavelet i) - T)) atTop (𝓝 0))

def homogeneousWaveletCharacterizationType : Prop :=
  ∀ {d : ℕ} (_hd : 0 < d)
    {φ ψ : SchwartzMap ℝ ℂ} {U : BinaryType d → Schwartz d}
    {V : ℤ → Submodule ℂ (EuclideanL2 d)} (h : TensorMultiresolution φ ψ U V)
    (r : HomogeneousResolution d) (s : ℝ) (p q : ℝ≥0∞),
    1 ≤ p → p < ∞ → 1 ≤ q → q < ∞ →
    let wavelet (i : HomogeneousIndex d) : PolynomialQuotient d :=
      Submodule.Quotient.mk ((homogeneousWavelet U i : Schwartz d) : Tempered.Distribution d)
    WaveletNormCharacterization (homogeneousBesovNorm r s p q)
      (homogeneousBesovCoefficientNorm s p q) (homogeneousCoefficients h) wavelet ∧
    WaveletNormCharacterization (homogeneousTriebelLizorkinNorm r s p q)
      (homogeneousTriebelLizorkinCoefficientNorm s p q) (homogeneousCoefficients h) wavelet ∧
    ∀ a : HomogeneousIndex d → ℂ,
      homogeneousBesovArrayNorm s p q a ≤ homogeneousBesovCoefficientNorm s p q a ∧
      homogeneousBesovCoefficientNorm s p q a ≤ (2 : ℝ≥0∞) ^ d * homogeneousBesovArrayNorm s p q a

def inhomogeneousWaveletCharacterizationType : Prop :=
  ∀ {d : ℕ} (_hd : 0 < d)
    {φ ψ : SchwartzMap ℝ ℂ} {U : BinaryType d → Schwartz d}
    {V : ℤ → Submodule ℂ (EuclideanL2 d)}, LineFunctions φ ψ →
    ∀ (_h : TensorMultiresolution φ ψ U V)
    (r : InhomogeneousResolution d) (s : ℝ) (p q : ℝ≥0∞),
    1 ≤ p → p < ∞ → 1 ≤ q → q < ∞ →
    let wavelet (i : InhomogeneousIndex d) : Tempered.Distribution d := inhomogeneousWavelet U i
    WaveletNormCharacterization (inhomogeneousBesovNorm r s p q)
      (inhomogeneousBesovCoefficientNorm s p q) (inhomogeneousCoefficients U) wavelet ∧
    WaveletNormCharacterization (inhomogeneousTriebelLizorkinNorm r s p q)
      (inhomogeneousTriebelLizorkinCoefficientNorm s p q) (inhomogeneousCoefficients U) wavelet ∧
    ∀ a : InhomogeneousIndex d → ℂ,
      inhomogeneousBesovArrayNorm s p q a ≤ inhomogeneousBesovCoefficientNorm s p q a ∧
      inhomogeneousBesovCoefficientNorm s p q a ≤ (2 : ℝ≥0∞) ^ d * inhomogeneousBesovArrayNorm s p q a

end
end Specs.FourierAN06.Scales
