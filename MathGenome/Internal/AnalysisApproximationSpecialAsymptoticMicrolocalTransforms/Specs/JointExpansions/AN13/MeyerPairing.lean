import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Scales.WaveletCoefficients

noncomputable section
open MeasureTheory Specs.AN06.Fourier FourierAN06.Meyer.Spec
open Specs.FourierAN06.Scales

namespace JointExpansions.AN13.MeyerPairing

abbrev RealL2 (d : ℕ) := Lp ℝ 2 (volume : Measure (Euclidean d))

def pairingType : Prop :=
  ∀ d : ℕ, 0 < d →
  Countable (InhomogeneousIndex d) ∧
  ∃ (φ ψ : SchwartzMap ℝ ℂ) (W : ℤ → Submodule ℂ AN06.Wavelets.L2)
    (U : BinaryType d → Schwartz d) (V : ℤ → Submodule ℂ (EuclideanL2 d))
    (B : HilbertBasis (InhomogeneousIndex d) ℂ (EuclideanL2 d))
    (R : HilbertBasis (InhomogeneousIndex d) ℝ (RealL2 d)),
    LineMultiresolution φ ψ W ∧ TensorMultiresolution φ ψ U V ∧
    (∀ i x, (inhomogeneousWavelet U i x).im = 0) ∧
    (∀ i, B i = (inhomogeneousWavelet U i).toLp 2) ∧
    (∀ i, Complex.ofRealCLM.compLp (R i) = B i) ∧
    (∀ f : EuclideanL2 d, ∀ i,
      inhomogeneousCoefficients U (Lp.toTemperedDistribution f) i = B.repr f i) ∧
    (∀ f : RealL2 d, ∀ i, B.repr (Complex.ofRealCLM.compLp f) i = ↑(R.repr f i)) ∧
    (∀ (f : RealL2 d) (s : Finset (InhomogeneousIndex d)) (a : InhomogeneousIndex d → ℂ),
      Complex.reCLM.compLp (∑ i ∈ s, a i • B i) = ∑ i ∈ s, (a i).re • R i ∧
      ‖f - ∑ i ∈ s, (a i).re • R i‖ ≤
        ‖Complex.ofRealCLM.compLp f - ∑ i ∈ s, a i • B i‖)

end JointExpansions.AN13.MeyerPairing
