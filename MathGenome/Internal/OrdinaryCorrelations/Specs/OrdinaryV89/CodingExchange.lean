import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingPairData
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingRaw
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingDilate
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingMarkChange

open Filter MeasureTheory
open scoped BigOperators ENNReal

namespace OrdinaryV89.CodingExchangeSpec

open CodingModelSpec CodingObservableSpec CodingDrawsSpec CodingRiskSpec
  CodingPairDataSpec CodingVersionsSpec

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {P : PrefixModel Ω}
variable {primes : Finset Nat.Primes} {H : ℕ} {C₀ : ℝ}

def pairMultiplier (r : PrimePair H C₀) : ℕ+ := ⟨pairProduct r, pairProduct_pos r⟩

def exchangeDomain (P : PrefixModel Ω) (r q : PrimePair H C₀) : Set Ω :=
  {x | PairDivides q (P.z x) ∧ P.u x * (pairProduct r : ℝ) ≤ (pairProduct q : ℝ)}

def exchangeMap (P : PrefixModel Ω) (r q : PrimePair H C₀) : Ω → Ω :=
  P.D (pairMultiplier r) ∘
    CodingRawSpec.inverse P.toPrefixData (pairMultiplier q) (P.dilationInverse _)

/-- The initial weight uses only the earlier primes, disjoint from the pool. -/
def SeedSeparated (π : CodingWeightSpec.DivisorLaw) (H : ℕ) (C₀ : ℝ)
    (primes : Finset Nat.Primes) : Prop :=
  π.usesPrimes primes ∧ Disjoint primes (pool H C₀)

def ExchangeTransport : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (P : PrefixModel Ω)
    {primes : Finset Nat.Primes} (π : CodingWeightSpec.DivisorLaw)
    (wIn : CodingWeightSpec.Cutoff primes)
    {H : ℕ} {C₀ : ℝ}, SeedSeparated π H C₀ primes →
    ∀ (b : ℕ) (r q : PrimePair H C₀), AdmissiblePairExchange b r q →
    let μ := (weightedPrefix P π wIn).restrict (exchangeDomain P r q)
    MeasurePreserving (exchangeMap P r q) μ
      ((weightedPrefix P π wIn).restrict (exchangeDomain P q r)) ∧
    ∀ᵐ x ∂μ,
      totalValuation H C₀ (P.z (exchangeMap P r q x)) = totalValuation H C₀ (P.z x) ∧
      exchangeWeight P q r (exchangeMap P r q x) = exchangeWeight P r q x

def MeanBounds : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] {P : PrefixModel Ω} (O : Observable P)
    {primes : Finset Nat.Primes} (π : CodingWeightSpec.DivisorLaw)
    (wIn : CodingWeightSpec.Cutoff primes)
    (H : ℕ) (C₀ D₀ : ℝ) (j : ℕ), j ≤ walkLength H C₀ →
    (bins H C₀).Nonempty → (∀ i ∈ bins H C₀, (binPrimes i).Nonempty) →
    (auxiliaryFactors H).Nonempty → markProbability H D₀ ∈ Set.Ioc 0 1 →
    PoolReadable H C₀ → ∀ t,
    meanDilatedRisk O π wIn H C₀ D₀ j t ∈ Set.Icc 0 (max t 0)

def MeanAntitone : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] {P : PrefixModel Ω} (O : Observable P)
    {primes : Finset Nat.Primes} (π : CodingWeightSpec.DivisorLaw)
    (wIn : CodingWeightSpec.Cutoff primes)
    (H : ℕ) (C₀ D₀ : ℝ), 0 < H →
    (bins H C₀).Nonempty → (∀ i ∈ bins H C₀, (binPrimes i).Nonempty) →
    (auxiliaryFactors H).Nonempty → markProbability H D₀ ∈ Set.Ioc 0 1 →
    PoolReadable H C₀ → ∀ t,
    AntitoneOn (fun j => meanDilatedRisk O π wIn H C₀ D₀ j t)
      (Set.Iic (walkLength H C₀))

def DifferenceNonnegative : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] {P : PrefixModel Ω} (O : Observable P)
    (H : ℕ) (C₀ : ℝ), 0 < H → PoolReadable H C₀ →
    ∀ᵐ x ∂P.toPrefixData.reference,
    ∀ (b d : ℕ+) (r : PrimePair H C₀) (w : Marks H C₀),
      (∀ p, w p ∈ Set.Icc 0 1) → ∀ ξ ∈ Set.Ico (0 : ℝ) 1, ∀ t,
      0 ≤ dilatedRisk O H C₀ b d w x ξ t -
        dilatedRisk O H C₀ (b * pairMultiplier r) d w x ξ t

def exchangeLoss {P : PrefixModel Ω} (O : Observable P)
    (H : ℕ) (C₀ D₀ : ℝ) (b d : ℕ+) (x : Ω) (w : Marks H C₀) (ξ t : ℝ) : ℝ :=
  ∑ a ∈ admissiblePairExchanges H C₀ b.val,
    exchangeWeight P a.1 a.2 x *
      (dilatedRisk O H C₀ b d w x ξ t -
        dilatedRisk O H C₀ (b * pairMultiplier a.1) d w x ξ t +
        markCost O H C₀ w a.2.1 (P.D ((b * pairMultiplier a.1) * d) x) ξ /
          markProbability H D₀)

def exchangeGain {P : PrefixModel Ω} (O : Observable P)
    (H : ℕ) (C₀ : ℝ) (b d : ℕ+) (x : Ω) (w : Marks H C₀) (ξ t : ℝ) : ℝ :=
  ∑ a ∈ admissiblePairExchanges H C₀ b.val,
    exchangeWeight P a.1 a.2 x *
      (dilatedRisk O H C₀ b d w x ξ t - dilatedRisk O H C₀ b d w x ξ (t - 1 / 2))

/-- The mark-averaged comparison before the change of variables. -/
def ForcedComparison : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] {P : PrefixModel Ω} (O : Observable P)
    (H : ℕ) (C₀ D₀ : ℝ), 0 < H → PoolReadable H C₀ →
    markProbability H D₀ ∈ Set.Ioc 0 1 →
    ∀ (b d : ℕ+) (r q : PrimePair H C₀),
      ∀ᵐ x ∂P.toPrefixData.reference.restrict (exchangeDomain P r q),
        ∀ ξ ∈ Set.Ico (0 : ℝ) 1, ∀ t,
        (∫ w, dilatedRisk O H C₀ (b * pairMultiplier r) d w x ξ t ∂marksLaw H C₀ D₀) ≤
          (∫ w, dilatedRisk O H C₀ b d w (exchangeMap P r q x) ξ (t - 1 / 2)
            ∂marksLaw H C₀ D₀) +
          (∫ w, markCost O H C₀ w q.1 (P.D ((b * pairMultiplier r) * d) x) ξ
            ∂marksLaw H C₀ D₀) / markProbability H D₀

/-- The two-step estimate with the multipliers and the offset still fixed. -/
def FixedComparison : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] {P : PrefixModel Ω} (O : Observable P)
    {primes : Finset Nat.Primes} (π : CodingWeightSpec.DivisorLaw)
    (wIn : CodingWeightSpec.Cutoff primes)
    (H : ℕ) (C₀ D₀ : ℝ), 0 < H → PoolReadable H C₀ →
    markProbability H D₀ ∈ Set.Ioc 0 1 → SeedSeparated π H C₀ primes →
    ∀ (b d : ℕ+) (ξ : ℝ), ξ ∈ Set.Ico 0 1 → ∀ t,
    (∫ x, ∫ w, exchangeGain O H C₀ b d x w ξ t ∂marksLaw H C₀ D₀
      ∂weightedPrefix P π wIn) ≤
    (∫ x, ∫ w, exchangeLoss O H C₀ D₀ b d x w ξ t ∂marksLaw H C₀ D₀
      ∂weightedPrefix P π wIn)

/-- The expectation in (compare), in the order marks, sample, offset and multipliers. -/
def MeanComparison : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] {P : PrefixModel Ω} (O : Observable P)
    {primes : Finset Nat.Primes} (π : CodingWeightSpec.DivisorLaw)
    (wIn : CodingWeightSpec.Cutoff primes)
    (H : ℕ) (C₀ D₀ : ℝ), 0 < H → PoolReadable H C₀ →
    markProbability H D₀ ∈ Set.Ioc 0 1 → SeedSeparated π H C₀ primes →
    (bins H C₀).Nonempty → (∀ i ∈ bins H C₀, (binPrimes i).Nonempty) →
    (auxiliaryFactors H).Nonempty → ∀ j, j + 2 ≤ walkLength H C₀ → ∀ t,
    let avg (F : (b d : ℕ+) → Ω → Marks H C₀ → ℝ → ℝ → ℝ) :=
      ∫ b, ∫ d, if hb : 0 < b then if hd : 0 < d then
        (∫ ξ, ∫ x, ∫ w, F ⟨b, hb⟩ ⟨d, hd⟩ x w ξ t ∂marksLaw H C₀ D₀
          ∂weightedPrefix P π wIn ∂offsetLaw)
        else 0 else 0 ∂auxiliaryLaw H ∂multiplierLaw H C₀ j
    avg (exchangeGain O H C₀) ≤ avg (exchangeLoss O H C₀ D₀)

end
end OrdinaryV89.CodingExchangeSpec
