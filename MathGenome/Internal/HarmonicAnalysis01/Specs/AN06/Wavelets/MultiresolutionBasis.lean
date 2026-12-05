import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Wavelets.MultiresolutionData

namespace AN06.Wavelets.Specs

/-- A wavelet for an orthonormal multiresolution gives a Hilbert basis of the
whole space, indexed by integer scales and integer translates. -/
def waveletHilbertBasis : Prop :=
  ∀ (V : ℤ → Submodule ℂ L2) (φ ψ : L2),
    IsMultiresolution V φ → IsWavelet V ψ →
    ∃ b : HilbertBasis (ℤ × ℤ) ℂ L2,
      ∀ j k : ℤ, b (j, k) = dyadicTranslate j k ψ

end AN06.Wavelets.Specs
