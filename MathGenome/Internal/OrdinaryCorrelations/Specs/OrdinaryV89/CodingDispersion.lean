import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingPosterior

open Filter Set MeasureTheory
open scoped ENNReal

namespace OrdinaryV89.CodingDispersionSpec

open CodingModelSpec CodingDrawsSpec CodingPosteriorSpec

noncomputable section

def Good {Ω : Type*} [MeasurableSpace Ω]
    (Q : PrefixData Ω) (H b : ℕ) (c : ℝ) : Set Ω :=
  {y | ∀ d ∈ auxiliaryFactors H,
    posterior Q H b y d ≤ ENNReal.ofReal (Real.exp (-c * logLogHeight H ^ 2))}

abbrev GoodType := ∀ {Ω : Type*} [MeasurableSpace Ω],
  PrefixData Ω → ℕ → ℕ → ℝ → Set Ω

open Classical in
def summary {Ω : Type*} [MeasurableSpace Ω]
    (Q : PrefixData Ω) (H b : ℕ) (c : ℝ) (y : Ω) : (ℕ → ℝ≥0∞) × Bool :=
  (posterior Q H b y, if y ∈ Good Q H b c then true else false)

/-- The posterior and the event can be read from the real cutoff and auxiliary
residues. The product identity gives joint independence with the whole pool. -/
def informationStatement : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (P : PrefixModel Ω) (H : ℕ) (C : ℝ) (b : ℕ),
    AdmissibleMultiplier H C b → Disjoint (pool H C) (auxiliaryPrimes H) →
    (auxiliaryFactors H).Nonempty → ∀ c : ℝ,
    let Q := P.toPrefixData
    (∃ f : ℝ × LocalCoordinates (auxiliaryPrimes H) → (ℕ → ℝ≥0∞) × Bool,
      Measurable f ∧ ∀ y, summary Q H b c y = f (Q.u y, auxiliaryCoordinates Q H y)) ∧
    (sampleLaw Q H b).map (fun y => (poolCoordinates Q H C b y, summary Q H b c y)) =
      (poolHaar H C).prod ((sampleLaw Q H b).map (summary Q H b c))

/-- In fact the auxiliary input can be reduced to the set of primes dividing
the sample, which uses only the residues modulo individual auxiliary primes. -/
def hitInformationStatement : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (Q : PrefixData Ω) (H b : ℕ) (c : ℝ),
    ∃ f : ℝ × Finset Nat.Primes → (ℕ → ℝ≥0∞) × Bool,
      Measurable f ∧ ∀ y, summary Q H b c y = f (Q.u y, hitPrimes Q H y)

/-- The constant is absolute, and the exceptional probability tends to zero
uniformly in the admissible multiplier for each fixed choice of range constants. -/
def dispersionStatement : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ (D C : ℝ), 1 < D → D + 20 < C →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ H : ℕ in atTop,
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : PrefixModel Ω) (b : ℕ),
        AdmissibleMultiplier H C b → sampleLaw P.toPrefixData H b
          (Good P.toPrefixData H b c)ᶜ ≤ ENNReal.ofReal ε

end
end OrdinaryV89.CodingDispersionSpec
