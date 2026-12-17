import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.DivisorPosteriorData
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingMixing

open Filter MeasureTheory

namespace ComplexShiftLimits.Companion.MarkMixingSpec

open OrdinaryV89 (ProfiniteInt)
open OrdinaryV89.CodingModelSpec (PrefixModel)
open OrdinaryV89.CodingMixingSpec (law mass adaptiveMass)
open ScoreDataSpec (AdmissibleMultiplier AllowedParameters auxiliaryFactors marksLaw)
open DivisorPosteriorDataSpec (originWeight offOriginWeight scaledLaw)

universe u

/-- The two mark densities have mean one at each residue and auxiliary choice. -/
def unbiasedWeightsStatement : Prop :=
  ∀ (F : Finset ℤ), 0 ∈ F → ∀ (C₀ D₀ : ℝ), AllowedParameters C₀ D₀ →
    ∀ᶠ H : ℕ in atTop, ∀ (b d : ℕ), AdmissibleMultiplier H C₀ b →
      d ∈ auxiliaryFactors H → ∀ z : ProfiniteInt,
        (∫ w, originWeight H C₀ D₀ b z w ∂marksLaw H C₀ D₀) = 1 ∧
        (∫ w, originWeight H C₀ D₀ b z w * offOriginWeight H C₀ D₀ b d z F w
          ∂marksLaw H C₀ D₀) = 1

/-- For each fixed auxiliary factor, the full change of mark law preserves
the probability of every measurable event in the upper sample. -/
def preservesSampleMarginalStatement : Prop :=
  ∀ (F : Finset ℤ), 0 ∈ F → ∀ (C₀ D₀ : ℝ), AllowedParameters C₀ D₀ →
    ∀ᶠ H : ℕ in atTop,
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : PrefixModel Ω) (b d : ℕ),
        AdmissibleMultiplier H C₀ b → d ∈ auxiliaryFactors H →
        ∀ s : Set Ω, MeasurableSet s →
          let Q := P.toPrefixData
          let μ := scaledLaw Q b d
          (∫ t, s.indicator (fun _ => (1 : ℝ)) t.1 *
            (originWeight H C₀ D₀ b (Q.z t.1) t.2 *
              offOriginWeight H C₀ D₀ b d (Q.z t.1) F t.2)
            ∂μ.prod (marksLaw H C₀ D₀)) = μ.real s

/-- Equation (mw) of C6.2. The height cutoff is uniform in admissible multipliers. -/
def weightMixingStatement : Prop :=
  ∀ (F : Finset ℤ), 0 ∈ F → ∀ (C₀ D₀ : ℝ), AllowedParameters C₀ D₀ →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ H : ℕ in atTop,
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : PrefixModel Ω) (b : ℕ),
        AdmissibleMultiplier H C₀ b →
        let Q := P.toPrefixData
        (∫ t, originWeight H C₀ D₀ b (Q.z t.1) t.2 *
          |mass Q H C₀ D₀ b F (fun _ _ => 1) t - 1| ∂law Q H C₀ D₀ b) ≤ ε

/-- Equation (mi) of C6.2. The supremum over eligible sets of at most
`(logHeight H)^2` primes is inside the expectation over samples and marks. -/
def adaptiveMixingStatement : Prop :=
  ∀ (F : Finset ℤ), 0 ∈ F → ∀ h ∈ F.erase 0, ∀ (C₀ D₀ : ℝ),
    AllowedParameters C₀ D₀ →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ H : ℕ in atTop,
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : PrefixModel Ω) (b : ℕ),
        AdmissibleMultiplier H C₀ b →
        let Q := P.toPrefixData
        (∫ t, originWeight H C₀ D₀ b (Q.z t.1) t.2 *
          adaptiveMass Q H C₀ D₀ b F h t ∂law Q H C₀ D₀ b) ≤ ε

end ComplexShiftLimits.Companion.MarkMixingSpec
