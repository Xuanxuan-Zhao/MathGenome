import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingRisk
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingWeight
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open MeasureTheory
open scoped BigOperators ENNReal

namespace OrdinaryV89.CodingPairDataSpec

open CodingModelSpec CodingObservableSpec CodingDrawsSpec CodingRiskSpec

noncomputable section

universe v
variable {Ω : Type v} [MeasurableSpace Ω] {primes : Finset Nat.Primes}

/-- The lower prefix in the temporary units of Section 8. -/
def unitCutoff : CodingModelSpec.Cutoff := ⟨1, zero_lt_one⟩

/-- Weight only the lower sample, with no normalization by the mass of the seed. -/
def weightedPrefix (P : PrefixModel Ω) (π : CodingWeightSpec.DivisorLaw)
    (wIn : CodingWeightSpec.Cutoff primes) : Measure Ω :=
  (P.M unitCutoff).withDensity fun x => ENNReal.ofReal (CodingWeightSpec.weight π wIn (P.z x))

def weightedExpectation (P : PrefixModel Ω) (π : CodingWeightSpec.DivisorLaw)
    (wIn : CodingWeightSpec.Cutoff primes) (F : Ω → ℝ) : ℝ :=
  ∫ x, F x ∂weightedPrefix P π wIn

/-- The risk at the dilation by the product of the two positive multipliers. -/
def dilatedRisk {P : PrefixModel Ω} (O : Observable P) (H : ℕ) (C₀ : ℝ)
    (b d : ℕ+) (w : Marks H C₀) (x : Ω) (ξ t : ℝ) : ℝ :=
  integratedRisk O H C₀ w (P.D (b * d) x) ξ t

/-- The independent draws besides the prefix sample retain their original laws. -/
def weightedSampleLaw (P : PrefixModel Ω) (π : CodingWeightSpec.DivisorLaw)
    (wIn : CodingWeightSpec.Cutoff primes) (H : ℕ) (C₀ D₀ : ℝ) (j : ℕ) :
    Measure (Ω × ((ℕ × ℕ × Marks H C₀) × ℝ)) :=
  (weightedPrefix P π wIn).prod ((jointLaw H C₀ D₀ j).prod offsetLaw)

/-- Average over the weighted prefix and the draws of the label product, auxiliary
integer, marks and offset. Both multiplier laws are supported on positive integers
in the source regime. -/
def meanDilatedRisk {P : PrefixModel Ω} (O : Observable P)
    (π : CodingWeightSpec.DivisorLaw) (wIn : CodingWeightSpec.Cutoff primes)
    (H : ℕ) (C₀ D₀ : ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  ∫ a, (let (x, (b, d, w), ξ) := a
    if hb : 0 < b then
      if hd : 0 < d then dilatedRisk O H C₀ ⟨b, hb⟩ ⟨d, hd⟩ w x ξ t else 0
    else 0) ∂weightedSampleLaw P π wIn H C₀ D₀ j

abbrev PoolPrime (H : ℕ) (C₀ : ℝ) := ↥(pool H C₀)

abbrev PrimePair (H : ℕ) (C₀ : ℝ) := PoolPrime H C₀ × PoolPrime H C₀

variable {H : ℕ} {C₀ : ℝ}

/-- The dyadic exponent of the bin containing the pool prime. -/
def binExponent (p : PoolPrime H C₀) : ↥(bins H C₀) :=
  let h := Finset.mem_biUnion.mp p.property
  ⟨h.choose, h.choose_spec.1⟩

/-- The ordinal number of a bin in increasing dyadic order, starting at one. -/
def binIndex (p : PoolPrime H C₀) : ℕ :=
  (((bins H C₀).orderIsoOfFin rfl).symm (binExponent p)).val + 1

def pairProduct (q : PrimePair H C₀) : ℕ :=
  q.1.val.val * q.2.val.val

theorem pairProduct_pos (q : PrimePair H C₀) : 0 < pairProduct q :=
  Nat.mul_pos q.1.val.property.pos q.2.val.property.pos

def pairBinIndex (q : PrimePair H C₀) : ℕ :=
  binIndex q.1 + binIndex q.2

def pairBinSize (q : PrimePair H C₀) : ℕ :=
  binSize (binExponent q.1).val * binSize (binExponent q.2).val

/-- The coefficient from matching the two sums of bin indices. -/
def pairCoefficient (r q : PrimePair H C₀) : ℝ :=
  if pairBinIndex r = pairBinIndex q then
    1 / ((binCount H C₀ : ℝ) * (max (pairBinSize q) (pairBinSize r) : ℝ))
  else 0

/-- All four labels are distinct and none divides the current multiplier. -/
def AdmissiblePairExchange (b : ℕ) (r q : PrimePair H C₀) : Prop :=
  r.1 ≠ r.2 ∧ q.1 ≠ q.2 ∧
  r.1 ≠ q.1 ∧ r.1 ≠ q.2 ∧ r.2 ≠ q.1 ∧ r.2 ≠ q.2 ∧
  ¬ (r.1.val.val ∣ b) ∧ ¬ (r.2.val.val ∣ b) ∧
  ¬ (q.1.val.val ∣ b) ∧ ¬ (q.2.val.val ∣ b)

def admissiblePairExchanges (H : ℕ) (C₀ : ℝ) (b : ℕ) :
    Finset (PrimePair H C₀ × PrimePair H C₀) := by
  classical
  exact Finset.univ.filter fun a => AdmissiblePairExchange b a.1 a.2

/-- Divisibility by the product of an ordered pair. -/
def PairDivides (q : PrimePair H C₀) (z : ProfiniteInt) : Prop :=
  letI : NeZero (pairProduct q) := ⟨(pairProduct_pos q).ne'⟩
  ProfiniteInt.Divides (pairProduct q) z

/-- The exchange coefficient at a lower sample, on the residue and real cutoffs. -/
def exchangeWeight (P : PrefixModel Ω) (r q : PrimePair H C₀) (x : Ω) : ℝ := by
  classical
  exact if PairDivides q (P.z x) ∧ P.u x * (pairProduct r : ℝ) ≤ (pairProduct q : ℝ) then
    pairCoefficient r q / (totalValuationAtLeastOne H C₀ (P.z x) : ℝ) ^ 2
  else 0

/-- The residue weight from the exchanges in the direction of increasing product. -/
def gainWeight (H : ℕ) (C₀ : ℝ) (b : ℕ) (z : ProfiniteInt) : ℝ := by
  classical
  exact (∑ a ∈ (admissiblePairExchanges H C₀ b).filter
      (fun a => pairProduct a.1 < pairProduct a.2),
      if PairDivides a.2 z then pairCoefficient a.1 a.2 else 0) /
    (totalValuationAtLeastOne H C₀ z : ℝ) ^ 2

def binExponentCorrectStatement : Prop :=
  ∀ {H : ℕ} {C₀ : ℝ} (p : PoolPrime H C₀) (i : ↥(bins H C₀)),
    p.val ∈ binPrimes i.val ↔ binExponent p = i

def weightedPrefixMassStatement : Prop :=
  ∀ {Ω : Type v} [MeasurableSpace Ω] {primes : Finset Nat.Primes}
    (P : PrefixModel Ω) (π : CodingWeightSpec.DivisorLaw)
    (wIn : CodingWeightSpec.Cutoff primes),
    weightedPrefix P π wIn Set.univ =
      ∫⁻ z, ENNReal.ofReal (CodingWeightSpec.weight π wIn z) ∂ProfiniteInt.haar

def weightedExpectationFormulaStatement : Prop :=
  ∀ {Ω : Type v} [MeasurableSpace Ω] {primes : Finset Nat.Primes}
    (P : PrefixModel Ω) (π : CodingWeightSpec.DivisorLaw)
    (wIn : CodingWeightSpec.Cutoff primes) (F : Ω → ℝ),
    weightedExpectation P π wIn F =
      ∫ x, CodingWeightSpec.weight π wIn (P.z x) * F x ∂P.M unitCutoff

abbrev unitCutoffType := CodingModelSpec.Cutoff
abbrev weightedPrefixType := ∀ {Ω : Type v} [MeasurableSpace Ω] {primes : Finset Nat.Primes},
  PrefixModel Ω → CodingWeightSpec.DivisorLaw → CodingWeightSpec.Cutoff primes → Measure Ω
abbrev weightedExpectationType := ∀ {Ω : Type v} [MeasurableSpace Ω] {primes : Finset Nat.Primes},
  PrefixModel Ω → CodingWeightSpec.DivisorLaw → CodingWeightSpec.Cutoff primes → (Ω → ℝ) → ℝ
abbrev dilatedRiskType := ∀ {Ω : Type v} [MeasurableSpace Ω] {P : PrefixModel Ω},
  Observable P → ∀ (H : ℕ) (C₀ : ℝ), ℕ+ → ℕ+ → Marks H C₀ → Ω → ℝ → ℝ → ℝ
abbrev weightedSampleLawType :=
  ∀ {Ω : Type v} [MeasurableSpace Ω] {primes : Finset Nat.Primes},
    PrefixModel Ω → CodingWeightSpec.DivisorLaw → CodingWeightSpec.Cutoff primes →
      ∀ (H : ℕ) (C₀ : ℝ), ℝ → ℕ → Measure (Ω × ((ℕ × ℕ × Marks H C₀) × ℝ))
abbrev meanDilatedRiskType :=
  ∀ {Ω : Type v} [MeasurableSpace Ω] {primes : Finset Nat.Primes} {P : PrefixModel Ω},
    Observable P → CodingWeightSpec.DivisorLaw → CodingWeightSpec.Cutoff primes →
      ℕ → ℝ → ℝ → ℕ → ℝ → ℝ
abbrev poolPrimeType := ℕ → ℝ → Type
abbrev primePairType := ℕ → ℝ → Type
abbrev binExponentType := ∀ {H : ℕ} {C₀ : ℝ}, PoolPrime H C₀ → ↥(bins H C₀)
abbrev binIndexType := ∀ {H : ℕ} {C₀ : ℝ}, PoolPrime H C₀ → ℕ
abbrev pairProductType := ∀ {H : ℕ} {C₀ : ℝ}, PrimePair H C₀ → ℕ
abbrev pairBinIndexType := pairProductType
abbrev pairBinSizeType := pairProductType
abbrev pairCoefficientType := ∀ {H : ℕ} {C₀ : ℝ}, PrimePair H C₀ → PrimePair H C₀ → ℝ
abbrev admissiblePairExchangeType :=
  ∀ {H : ℕ} {C₀ : ℝ}, ℕ → PrimePair H C₀ → PrimePair H C₀ → Prop
abbrev admissiblePairExchangesType :=
  ∀ (H : ℕ) (C₀ : ℝ), ℕ → Finset (PrimePair H C₀ × PrimePair H C₀)
abbrev pairDividesType := ∀ {H : ℕ} {C₀ : ℝ}, PrimePair H C₀ → ProfiniteInt → Prop
abbrev exchangeWeightType :=
  ∀ {Ω : Type v} [MeasurableSpace Ω] {H : ℕ} {C₀ : ℝ},
    PrefixModel Ω → PrimePair H C₀ → PrimePair H C₀ → Ω → ℝ
abbrev gainWeightType := ℕ → ℝ → ℕ → ProfiniteInt → ℝ

end

end OrdinaryV89.CodingPairDataSpec
