import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.DivisorPosteriorData
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingDispersion

open Filter MeasureTheory
open scoped ENNReal

namespace ComplexShiftLimits.Companion.PosteriorDispersionSpec

open OrdinaryV89.CodingModelSpec (PrefixModel)
open OrdinaryV89.CodingPosteriorSpec
  (LocalCoordinates auxiliaryCoordinates hitPrimes poolCoordinates poolHaar)
open OrdinaryV89.CodingDispersionSpec (Good summary)
open DivisorPosteriorDataSpec (joint sampleLaw posterior)
open ScoreDataSpec (AdmissibleMultiplier auxiliaryFactors auxiliaryPrimes)

universe u

/-- Companion Lemma C6.1 and its conditional-law formula. The identity on
rectangles tests the entire completed sample. The good event bounds all
posterior atoms on the finite auxiliary support, and the product law gives
independence of the pool from the pair of the posterior and the event. -/
def dispersionStatement : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ D₀ C₀ : ℝ, 1 < D₀ → D₀ + 20 < C₀ →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ H : ℕ in atTop,
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : PrefixModel Ω) (b : ℕ),
        AdmissibleMultiplier H C₀ b →
        let Q := P.toPrefixData
        let μ := sampleLaw Q H b
        IsProbabilityMeasure μ ∧
        (∀ d, Measurable (fun y => posterior Q H b y d)) ∧
        (∀ᵐ y ∂μ, (∑ d ∈ auxiliaryFactors H, posterior Q H b y d) = 1) ∧
        (∀ s : Set Ω, NullMeasurableSet s Q.reference → ∀ d : ℕ,
          joint Q H b (s ×ˢ {d}) = ∫⁻ y in s, posterior Q H b y d ∂μ) ∧
        MeasurableSet (Good Q H b c) ∧
        μ (Good Q H b c)ᶜ ≤ ENNReal.ofReal ε ∧
        (∃ f : ℝ × LocalCoordinates (auxiliaryPrimes H) → (ℕ → ℝ≥0∞) × Bool,
          Measurable f ∧
          ∀ y, summary Q H b c y = f (Q.u y, auxiliaryCoordinates Q H y)) ∧
        (∃ f : ℝ × Finset Nat.Primes → (ℕ → ℝ≥0∞) × Bool,
          Measurable f ∧ ∀ y, summary Q H b c y = f (Q.u y, hitPrimes Q H y)) ∧
        μ.map (fun y => (poolCoordinates Q H C₀ b y, summary Q H b c y)) =
          (poolHaar H C₀).prod (μ.map (summary Q H b c))

end ComplexShiftLimits.Companion.PosteriorDispersionSpec
