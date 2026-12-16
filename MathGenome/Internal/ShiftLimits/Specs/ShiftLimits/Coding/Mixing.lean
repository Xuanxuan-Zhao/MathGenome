import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingMixing

open Filter MeasureTheory
open scoped BigOperators

namespace ShiftLimits.Coding.MixingSpec
open OrdinaryV89

open OrdinaryV89.CodingModelSpec OrdinaryV89.CodingDrawsSpec
open OrdinaryV89.CodingHitsSpec OrdinaryV89.CodingMixingSpec
open OrdinaryV89.CodingDispersionSpec

/-- Equation (unbias), expressed directly using the origin and off-origin weights. -/
def unbiasedWeightsStatement : Prop :=
  ∀ (F : Finset ℤ), 0 ∈ F → ∀ (C D : ℝ), 1 < D → D + 20 < C →
    ∀ᶠ H : ℕ in atTop, ∀ (b d : ℕ), AdmissibleMultiplier H C b →
      d ∈ auxiliaryFactors H → ∀ z : ProfiniteInt,
        (∫ w, originWeight H C D b z w ∂marksLaw H C D) = 1 ∧
        (∫ w, originWeight H C D b z w * offOriginWeight H C D b d z F w
          ∂marksLaw H C D) = 1

/-- At a fixed auxiliary factor, weighting by the full row preserves the probability
of every measurable event in the entire dilated sample. -/
def preservesSampleMarginalStatement : Prop :=
  ∀ (F : Finset ℤ), 0 ∈ F → ∀ (C D : ℝ), 1 < D → D + 20 < C →
    ∀ᶠ H : ℕ in atTop,
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : PrefixModel Ω) (b d : ℕ),
        AdmissibleMultiplier H C b → d ∈ auxiliaryFactors H →
        ∀ s : Set Ω, MeasurableSet s →
          let Q := P.toPrefixData
          let μ := OrdinaryV89.CodingPosteriorSpec.scaledLaw Q b d
          (∫ t, s.indicator (fun _ => (1 : ℝ)) t.1 *
            (originWeight H C D b (Q.z t.1) t.2 *
              offOriginWeight H C D b d (Q.z t.1) F t.2)
            ∂μ.prod (marksLaw H C D)) = μ.real s

/-- Equation (mw). The cutoff for a tolerance is uniform in the multiplier. -/
def weightMixingStatement : Prop :=
  ∀ (F : Finset ℤ), 0 ∈ F → ∀ (C D : ℝ), 1 < D → D + 20 < C →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ H : ℕ in atTop,
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : PrefixModel Ω) (b : ℕ),
        AdmissibleMultiplier H C b →
        let Q := P.toPrefixData
        |∫ t, originWeight H C D b (Q.z t.1) t.2 *
          |mass Q H C D b F (fun _ _ => 1) t - 1| ∂law Q H C D b| ≤ ε

/-- Equation (mi). The supremum in `adaptiveMass` is taken separately at each
realization of the sample and marks. -/
def adaptiveMixingStatement : Prop :=
  ∀ (F : Finset ℤ), 0 ∈ F → ∀ h ∈ F.erase 0, ∀ (C D : ℝ), 1 < D → D + 20 < C →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ H : ℕ in atTop,
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : PrefixModel Ω) (b : ℕ),
        AdmissibleMultiplier H C b →
        let Q := P.toPrefixData
        |∫ t, originWeight H C D b (Q.z t.1) t.2 *
          adaptiveMass Q H C D b F h t ∂law Q H C D b| ≤ ε

/-- The good-event estimate for the sum of the squared individual-prime masses. -/
def adaptiveSecondMomentStatement : Prop :=
  ∀ (F : Finset ℤ), 0 ∈ F → ∀ h ∈ F.erase 0, ∀ (C D : ℝ), 1 < D → D + 20 < C →
    ∀ c ε : ℝ, 0 < c → 0 < ε → ∀ᶠ H : ℕ in atTop,
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : PrefixModel Ω) (b : ℕ),
        AdmissibleMultiplier H C b →
        let Q := P.toPrefixData
        (∫ t, (Good Q H b c).indicator (fun _ => (1 : ℝ)) t.1 *
          originWeight H C D b (Q.z t.1) t.2 *
          ∑ p ∈ eligiblePrimes H C b,
            (mass Q H C D b F (fun d z =>
              if p ∈ hitPrimes H C b d z h then 1 else 0) t) ^ 2
          ∂law Q H C D b) ≤ ε * logHeight H ^ (-2 : ℝ)

end ShiftLimits.Coding.MixingSpec
