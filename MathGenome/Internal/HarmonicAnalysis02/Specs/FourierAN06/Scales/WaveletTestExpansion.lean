import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Scales.WaveletCoefficients

/-! Schwartz test reconstruction for the Meyer bases in AN06-D04-12. -/

noncomputable section

open MeasureTheory
open _root_.Specs.AN06.Fourier
open _root_.FourierAN06.Meyer.Spec
  (BinaryType Translation WaveletType HomogeneousIndex InhomogeneousIndex
    EuclideanL2 TensorMultiresolution dyadicSchwartz translationVector)

namespace Specs.FourierAN06.Scales

/-- The bilinear integral pairing used for coefficients against real wavelet tests. -/
def waveletTestPairing {d : ℕ} (v w : Schwartz d) : ℂ :=
  ∫ x, v x * w x ∂volume

abbrev waveletTestPairingType := type_of% (@waveletTestPairing)

/-- Arbitrary decay in integer scale and translation for tests with all moments zero. -/
def homogeneousTestCoefficientDecayType : Prop :=
  ∀ {d : ℕ} {φ ψ : SchwartzMap ℝ ℂ} {U : BinaryType d → Schwartz d}
    {V : ℤ → Submodule ℂ (EuclideanL2 d)}, 0 < d →
    TensorMultiresolution φ ψ U V → ∀ (v : momentTests d) (N : ℕ),
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i : HomogeneousIndex d,
      ‖waveletTestPairing (v : Schwartz d) (homogeneousWavelet U i)‖ ≤
        C / ((2 : ℝ) ^ (i.1.natAbs * N) * (1 + ‖translationVector i.2.2‖) ^ N)

/-- Arbitrary decay in nonnegative scale and translation, including the scaling tests at zero. -/
def inhomogeneousTestCoefficientDecayType : Prop :=
  ∀ {d : ℕ} {φ ψ : SchwartzMap ℝ ℂ} {U : BinaryType d → Schwartz d}
    {V : ℤ → Submodule ℂ (EuclideanL2 d)}, 0 < d →
    TensorMultiresolution φ ψ U V → ∀ (v : Schwartz d) (N : ℕ),
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ k : Translation d, ‖waveletTestPairing v (inhomogeneousWavelet U (.inl k))‖ ≤
        C / (1 + ‖translationVector k‖) ^ N) ∧
      (∀ (j : ℕ) (ε : WaveletType d) (k : Translation d),
        ‖waveletTestPairing v (inhomogeneousWavelet U (.inr (j, ε, k)))‖ ≤
          C / ((2 : ℝ) ^ (j * N) * (1 + ‖translationVector k‖) ^ N))

/-- Every Schwartz seminorm of the normalized affine tests has polynomial growth. -/
def dyadicSchwartzSeminormGrowthType : Prop :=
  ∀ {d : ℕ} (U : BinaryType d → Schwartz d) (a b : ℕ),
    ∃ (C : ℝ) (M : ℕ), 0 ≤ C ∧
      ∀ (j : ℤ) (ε : BinaryType d) (k : Translation d),
        SchwartzMap.seminorm ℂ a b (dyadicSchwartz j k (U ε)) ≤
          C * (2 : ℝ) ^ (j.natAbs * M) * (1 + ‖translationVector k‖) ^ M

/-- Absolute summability in each inherited Schwartz seminorm on the moment subspace. -/
def homogeneousTestSeminormSummableType : Prop :=
  ∀ {d : ℕ} {φ ψ : SchwartzMap ℝ ℂ} {U : BinaryType d → Schwartz d}
    {V : ℤ → Submodule ℂ (EuclideanL2 d)}, 0 < d →
    TensorMultiresolution φ ψ U V → ∀ (v : momentTests d) (a b : ℕ),
      Summable (fun i : HomogeneousIndex d => SchwartzMap.seminorm ℂ a b
        (waveletTestPairing (v : Schwartz d) (homogeneousWavelet U i) • homogeneousWavelet U i))

/-- Absolute summability in each Schwartz seminorm for the inhomogeneous basis. -/
def inhomogeneousTestSeminormSummableType : Prop :=
  ∀ {d : ℕ} {φ ψ : SchwartzMap ℝ ℂ} {U : BinaryType d → Schwartz d}
    {V : ℤ → Submodule ℂ (EuclideanL2 d)}, 0 < d →
    TensorMultiresolution φ ψ U V → ∀ (v : Schwartz d) (a b : ℕ),
      Summable (fun i : InhomogeneousIndex d => SchwartzMap.seminorm ℂ a b
        (waveletTestPairing v (inhomogeneousWavelet U i) • inhomogeneousWavelet U i))

/-- The net over finite subsets of the homogeneous basis reconstructs the test in the moment subspace. -/
def homogeneousTestHasSumType : Prop :=
  ∀ {d : ℕ} {φ ψ : SchwartzMap ℝ ℂ} {U : BinaryType d → Schwartz d}
    {V : ℤ → Submodule ℂ (EuclideanL2 d)}, 0 < d →
    ∀ (h : TensorMultiresolution φ ψ U V) (v : momentTests d),
      HasSum (fun i : HomogeneousIndex d =>
        waveletTestPairing (v : Schwartz d) (homogeneousWavelet U i) • homogeneousMomentWavelet h i) v

/-- The net over finite subsets of the inhomogeneous basis reconstructs the Schwartz test. -/
def inhomogeneousTestHasSumType : Prop :=
  ∀ {d : ℕ} {φ ψ : SchwartzMap ℝ ℂ} {U : BinaryType d → Schwartz d}
    {V : ℤ → Submodule ℂ (EuclideanL2 d)}, 0 < d →
    TensorMultiresolution φ ψ U V → ∀ v : Schwartz d,
      HasSum (fun i : InhomogeneousIndex d =>
        waveletTestPairing v (inhomogeneousWavelet U i) • inhomogeneousWavelet U i) v

end Specs.FourierAN06.Scales
