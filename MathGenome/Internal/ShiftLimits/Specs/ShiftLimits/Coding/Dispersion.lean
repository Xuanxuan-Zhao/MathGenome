import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingDispersion

open Filter MeasureTheory
open scoped ENNReal

namespace Specs.ShiftLimits.Coding.Dispersion

open OrdinaryV89.CodingModelSpec OrdinaryV89.CodingDrawsSpec
  OrdinaryV89.CodingPosteriorSpec OrdinaryV89.CodingDispersionSpec

/-- Lemma 13.1 and the posterior formula. The sample is the dilation of an
independent draw from the unit prefix and the auxiliary reciprocal-product law.
The posterior normalizes the weights `1/d` subject to divisibility and the real
cutoff. Its joint-law identity tests events in the entire completed sample. -/
def dispersionStatement : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ D C : ℝ, 1 < D → D + 20 < C →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ H : ℕ in atTop,
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : PrefixModel Ω) (b : ℕ),
        AdmissibleMultiplier H C b →
        let Q := P.toPrefixData
        let μ := sampleLaw Q H b
        IsProbabilityMeasure μ ∧
        (∀ d, Measurable (fun y => posterior Q H b y d)) ∧
        (∀ᵐ y ∂μ, (∑ d ∈ auxiliaryFactors H, posterior Q H b y d) = 1) ∧
        (∀ (s : Set Ω), NullMeasurableSet s Q.reference → ∀ d : ℕ,
          joint Q H b (s ×ˢ {d}) = ∫⁻ y in s, posterior Q H b y d ∂μ) ∧
        MeasurableSet (Good Q H b c) ∧
        μ (Good Q H b c)ᶜ ≤ ENNReal.ofReal ε ∧
        (∃ f : ℝ × LocalCoordinates (auxiliaryPrimes H) → (ℕ → ℝ≥0∞) × Bool,
          Measurable f ∧ ∀ y, summary Q H b c y = f (Q.u y, auxiliaryCoordinates Q H y)) ∧
        (∃ f : ℝ × Finset Nat.Primes → (ℕ → ℝ≥0∞) × Bool,
          Measurable f ∧ ∀ y, summary Q H b c y = f (Q.u y, hitPrimes Q H y)) ∧
        μ.map (fun y => (poolCoordinates Q H C b y, summary Q H b c y)) =
          (poolHaar H C).prod (μ.map (summary Q H b c))

end Specs.ShiftLimits.Coding.Dispersion
