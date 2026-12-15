import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingSlots
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingEnergy

open Filter MeasureTheory
open scoped BigOperators

namespace OrdinaryV89.CodingForceCostSpec

open CodingModelSpec CodingObservableSpec CodingSeedSpec CodingScaleSpec
  CodingDrawsSpec CodingPairDataSpec CodingRiskSpec

noncomputable section
universe v

/-- The forced-mark term in (compare), in the temporary units of the seed.
The seed weight is supplied by the lower marginal of `weightedSampleLaw`. -/
def forcedMarkMean {Ω : Type v} [MeasurableSpace Ω] {Q : PrefixModel Ω}
    {primes : Finset Nat.Primes} (O : Observable Q) (π : CodingWeightSpec.DivisorLaw)
    (wIn : CodingWeightSpec.Cutoff primes) (H : ℕ) (C D : ℝ) (j : ℕ) : ℝ :=
  ∫ a, (let (x, (b, d, w), ξ) := a
    if hb : 0 < b then
      if hd : 0 < d then
        ∑ e ∈ admissiblePairExchanges H C b,
          exchangeWeight Q e.1 e.2 x *
            (markCost O H C w e.2.1
              (Q.D ⟨b * pairProduct e.1 * d, Nat.mul_pos (Nat.mul_pos hb (pairProduct_pos e.1)) hd⟩ x) ξ / markProbability H D)
      else 0
    else 0) ∂weightedSampleLaw Q π wIn H C D j

/-- The bound for the second term on the left of (compare), uniformly in the
specified range of walk steps. The cost is independent of the risk threshold. -/
def forcedMarkBoundStatement : Prop :=
  ∀ {Ω : Type v} [MeasurableSpace Ω] {P : PrefixModel Ω} (O : Observable P)
    {η : ℝ} (s : Seed O η),
    ∃ Q : PrefixModel Ω, Rescales P Q s.T₀.val s.T₀.property ∧
      ∃ O' : Observable Q, O'.V = O.V ∧ O'.χ = O.χ ∧
        (∀ i, letter O' i = letter O i) ∧
        ∀ C D : ℝ, 1 < D → D + 20 < C →
          ∀ ε : ℝ, 0 < ε → ∀ᶠ H : ℕ in atTop, ∀ j : ℕ,
            walkLength H C / 2 ≤ j → j + 2 ≤ walkLength H C →
              forcedMarkMean O' s.π₀ s.wIn H C D j ≤ 12 * η + ε

end
end OrdinaryV89.CodingForceCostSpec
