import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.InitialCodeData
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.RiskData
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.DivisorPosteriorData

open Filter MeasureTheory OrdinaryV89
open scoped BigOperators

namespace ComplexShiftLimits.Companion.MarkEnergySpec

open CodingModelSpec CodingObservableSpec CodingScaleSpec CodingSeedSpec

noncomputable section

universe u

/-- The expectation in (key) of the arithmetic companion, in the temporary units.
The test primes are the pool primes that do not divide the fixed multiplier. -/
def meanMarkCost {Ω : Type u} [MeasurableSpace Ω] {Q : PrefixModel Ω}
    (O : Observable Q) (ρ : ProfiniteInt → ℝ) (H : ℕ) (C₀ D₀ : ℝ) (b : ℕ+) : ℝ := by
  classical
  exact ∫ draw,
    let x := draw.1.1
    let d := DivisorPosteriorDataSpec.positiveScale draw.1.2
    let w := draw.2.1
    let ξ := draw.2.2
    let z := Q.z x
    let y := Q.D (b * d) x
    ρ z / (ScoreDataSpec.totalValuationAtLeastOne H C₀ z : ℝ) *
      ∑ p ∈ (DivisorPosteriorDataSpec.eligiblePrimes H C₀ b.val).filter
        (fun p => ProfiniteInt.Divides p.val.val z),
        RiskDataSpec.markCostValue O H C₀ w p y ξ / ScoreDataSpec.markProbability H D₀
    ∂DivisorPosteriorDataSpec.drawLaw Q.toPrefixData H C₀ D₀

/-- Companion C7.1. With the seed and prime-range parameters fixed, the error
above `6 * η` can be made arbitrarily small uniformly in the admissible multiplier. -/
def markEnergyStatement : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {P : PrefixModel Ω} (O : Observable P)
    {η : ℝ} (s : Seed O η),
    ∃ Q : PrefixModel Ω, Rescales P Q s.T₀.val s.T₀.property ∧
      ∃ O' : Observable Q, O'.V = O.V ∧ O'.χ = O.χ ∧
        (∀ i, letter O' i = letter O i) ∧
        ∀ C₀ D₀ : ℝ, ScoreDataSpec.AllowedParameters C₀ D₀ →
          ∀ ε > (0 : ℝ), ∀ᶠ H : ℕ in atTop, ∀ b : ℕ+,
            ScoreDataSpec.AdmissibleMultiplier H C₀ b.val →
              meanMarkCost O' s.rho H C₀ D₀ b ≤ 6 * η + ε

end

end ComplexShiftLimits.Companion.MarkEnergySpec
