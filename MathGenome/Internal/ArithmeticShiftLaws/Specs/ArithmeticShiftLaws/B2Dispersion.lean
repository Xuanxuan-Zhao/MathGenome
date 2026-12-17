import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.BScores
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingDispersion

open Filter MeasureTheory
open scoped ENNReal BigOperators

namespace ArithmeticShiftLaws.B2DispersionSpecs

open BScoresSpecs
open OrdinaryV89.CodingPosteriorSpec
  (LocalCoordinates auxiliaryCoordinates hitPrimes poolCoordinates poolHaar)
open OrdinaryV89.CodingDispersionSpec (Good summary)

noncomputable section

universe u

/-- The conditional mass is the normalized reciprocal weight subject to the
divisibility and position constraints. Its extension off the auxiliary support is zero. -/
def posteriorFormulaStatement : Prop := by
  classical
  exact ∀ {Ω : Type u} [MeasurableSpace Ω] (Q : BPrefixModelSpecs.prefixDataValue Ω)
      (H b : ℕ) (y : Ω),
    let mass := fun d : ℕ =>
      if hd : 0 < d then
        letI : NeZero d := ⟨hd.ne'⟩
        if d ∈ auxiliaryFactorsValue H ∧ ResidueSpecs.dividesValue d (Q.z y) ∧
            Q.u y ≤ (b : ℝ) * d then (d : ℝ≥0∞)⁻¹ else 0
      else 0
    ∀ d : ℕ, posteriorValue Q H b y d =
      (∑ e ∈ auxiliaryFactorsValue H, mass e)⁻¹ * mass d

/-- MB.2. The same absolute constant works for each fixed choice of ranges.
The exceptional probability tends to zero uniformly in the admissible multiplier.
The rectangle identities specify conditioning on the entire completed upper sample.
The product law supplies both mutually independent Haar coordinates and their
joint independence from the posterior and the good event. -/
def dispersionStatement : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ D₀ C₀ : ℝ, 1 < D₀ → D₀ + 20 < C₀ →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ H : ℕ in atTop,
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : BPrefixModelSpecs.prefixModelValue Ω) (b : ℕ),
        admissibleMultiplierValue H C₀ b →
        let Q := P.toPrefixData
        let μ := sampleLawValue Q H b
        IsProbabilityMeasure μ ∧
        (∀ d, Measurable (fun y => posteriorValue Q H b y d)) ∧
        (∀ᵐ y ∂μ, (∑ d ∈ auxiliaryFactorsValue H, posteriorValue Q H b y d) = 1) ∧
        (∀ s : Set Ω, NullMeasurableSet s Q.reference → ∀ d : ℕ,
          jointValue Q H b (s ×ˢ {d}) = ∫⁻ y in s, posteriorValue Q H b y d ∂μ) ∧
        MeasurableSet (Good Q H b c) ∧
        μ (Good Q H b c)ᶜ ≤ ENNReal.ofReal ε ∧
        (∀ y ∈ Good Q H b c, ∀ d : ℕ,
          posteriorValue Q H b y d ≤ ENNReal.ofReal (Real.exp (-c * logLogHeightValue H ^ 2))) ∧
        (∃ f : ℝ × LocalCoordinates (auxiliaryPrimesValue H) → (ℕ → ℝ≥0∞) × Bool,
          Measurable f ∧
          ∀ y, summary Q H b c y = f (Q.u y, auxiliaryCoordinates Q H y)) ∧
        (∃ f : ℝ × Finset Nat.Primes → (ℕ → ℝ≥0∞) × Bool,
          Measurable f ∧ ∀ y, summary Q H b c y = f (Q.u y, hitPrimes Q H y)) ∧
        Measurable (poolCoordinates Q H C₀ b) ∧
        μ.map (fun y => (poolCoordinates Q H C₀ b y, summary Q H b c y)) =
          (poolHaar H C₀).prod (μ.map (summary Q H b c))

end
end ArithmeticShiftLaws.B2DispersionSpecs
