import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingPosterior
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingScale
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingSeed
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingSelections

open Filter MeasureTheory
open scoped BigOperators

namespace ShiftLimits.Coding.EnergySpec

open OrdinaryV89
open CodingModelSpec CodingObservableSpec CodingScaleSpec CodingSeedSpec
  CodingDrawsSpec CodingSelectionsSpec CodingRiskSpec CodingHitsSpec
open CodingPosteriorSpec (positiveScale)

noncomputable section

universe v

/-- Theorem 14.1. The seed is fixed in the original units. In the units of
its prefix, the bound holds eventually in the height, uniformly in the
admissible multiplier. The four draws in the integral are independent. -/
def energyStatement : Prop := by
  classical
  exact
    ∀ {Ω : Type v} [MeasurableSpace Ω] {P : PrefixModel Ω} (O : Observable P)
      {η : ℝ} (seed : Seed O η),
      ∃ Q : PrefixModel Ω, Rescales P Q seed.T₀.val seed.T₀.property ∧
        ∃ O' : Observable Q, O'.V = O.V ∧ O'.χ = O.χ ∧
          (∀ i, letter O' i = letter O i) ∧
          ∀ C D : ℝ, 1 < D → D + 20 < C →
            ∀ ε > (0 : ℝ), ∀ᶠ H : ℕ in atTop, ∀ b : ℕ+,
              AdmissibleMultiplier H C b.val →
                (∫ draw,
                  let x := draw.1
                  let d := positiveScale draw.2.1
                  let w := draw.2.2.1
                  let ξ := draw.2.2.2
                  let z := Q.z x
                  let y := Q.D (b * d) x
                  seed.rho z / ((max 1 (∑ p : PoolPrime H C, valuationNat p.val z) : ℕ) : ℝ) *
                    ∑ p ∈ (eligiblePrimes H C b.val).filter
                      (fun p => ProfiniteInt.Divides p.val.val z),
                      markCost O' H C w p y ξ / markProbability H D
                  ∂sampleLaw Q H C D) ≤ 6 * η + ε

end

end ShiftLimits.Coding.EnergySpec
