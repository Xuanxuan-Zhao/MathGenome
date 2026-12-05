import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Scales.DyadicNorms
import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Scales.PolynomialQuotient

/-! Frequency support, regular representatives, and reconstruction for AN06-D04-05. -/

open Set Filter
open scoped Topology

namespace Specs.FourierAN06.Scales

open Specs.AN06.Fourier

noncomputable section

/-- The Fourier transform annihilates every test supported off the indicated closed set. -/
def FrequencySupported {d : ℕ} (T : Tempered.Distribution d) (K : Set (Euclidean d)) : Prop :=
  ∀ v : Schwartz d, Disjoint (tsupport (v : Euclidean d → ℂ)) K →
    Tempered.fourier d T v = 0

abbrev frequencySupportedType := type_of% (@FrequencySupported)
abbrev frequencySupported : frequencySupportedType := @FrequencySupported

def blockFrequencySupportedType : Prop :=
  ∀ {d : ℕ} (a : CompactSymbol d) (T : Tempered.Distribution d),
    FrequencySupported (block a T) (tsupport (a : Euclidean d → ℂ))

def annularBlockFrequencySupportedType : Prop :=
  ∀ {d : ℕ} (a : AnnularSymbol d) (j : ℤ) (Q : PolynomialQuotient d),
    FrequencySupported (annularBlock a j Q)
      {ξ | a.innerRadius * (2 : ℝ) ^ j ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ a.outerRadius * (2 : ℝ) ^ j}

def canonicalInhomogeneousBlockFrequencySupportedType : Prop :=
  ∀ {d : ℕ} (χ : DyadicCutoff d) (j : ℕ) (T : Tempered.Distribution d),
    FrequencySupported (canonicalInhomogeneousBlock χ j T)
      (match j with
        | 0 => {ξ | ‖ξ‖ ≤ 2}
        | k + 1 => {ξ | (2 : ℝ) ^ k ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ (2 : ℝ) ^ (k + 2)})

def canonicalInhomogeneousBlockRegularType : Prop :=
  ∀ {d : ℕ} (χ : DyadicCutoff d) (j : ℕ) (T : Tempered.Distribution d),
    ∃ h : (canonicalInhomogeneousBlockFun χ j T).HasTemperateGrowth,
      Tempered.regularFunction h = canonicalInhomogeneousBlock χ j T

def canonicalHomogeneousBlockRegularType : Prop :=
  ∀ {d : ℕ} (χ : DyadicCutoff d) (j : ℤ) (Q : PolynomialQuotient d),
    ∃ h : (canonicalHomogeneousBlockFun χ j Q).HasTemperateGrowth,
      Tempered.regularFunction h = canonicalHomogeneousBlock χ j Q

def canonicalInhomogeneousReconstructionType : Prop :=
  ∀ {d : ℕ} (χ : DyadicCutoff d) (T : Tempered.Distribution d),
    Tendsto (fun J : ℕ => ∑ j ∈ Finset.range (J + 1), canonicalInhomogeneousBlock χ j T)
      atTop (𝓝 T)

def inhomogeneousReconstructionType : Prop :=
  ∀ {d : ℕ} (r : InhomogeneousResolution d) (T : Tempered.Distribution d),
    HasSum (fun j => inhomogeneousBlock r j T) T

def homogeneousReconstructionType : Prop :=
  ∀ {d : ℕ} (r : HomogeneousResolution d) (Q : PolynomialQuotient d),
    HasSum (fun j => (polynomials d).mkQ (homogeneousBlock r j Q)) Q

def canonicalHomogeneousReconstructionType : Prop :=
  ∀ {d : ℕ} (χ : DyadicCutoff d) (Q : PolynomialQuotient d),
    HasSum (fun j => (polynomials d).mkQ (canonicalHomogeneousBlock χ j Q)) Q

def homogeneousBlockSeparationType : Prop :=
  ∀ {d : ℕ} (r : HomogeneousResolution d) {Q R : PolynomialQuotient d},
    (∀ j, homogeneousBlock r j Q = homogeneousBlock r j R) → Q = R

def canonicalHomogeneousBlockSeparationType : Prop :=
  ∀ {d : ℕ} (χ : DyadicCutoff d) {Q R : PolynomialQuotient d},
    (∀ j, canonicalHomogeneousBlock χ j Q = canonicalHomogeneousBlock χ j R) → Q = R

end

end Specs.FourierAN06.Scales
