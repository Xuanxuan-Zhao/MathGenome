import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingWeight
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Powerset
import Mathlib.NumberTheory.PrimeCounting

open MeasureTheory

namespace OrdinaryV89.AffineCentreSpec

noncomputable section

/-- The exponent of the upper endpoint of the prime window. -/
def windowExponent (lambda₀ : ℝ) : ℝ := Real.exp lambda₀

/-- The maximal number of window primes allowed after division. -/
def cutoffCount (lambda₀ : ℝ) : ℕ := ⌈2 * lambda₀⌉₊

/-- The number of extra primes required at a reading. -/
def extraCount (lambda₀ : ℝ) : ℕ := cutoffCount lambda₀ + 4

/-- The primes in the real interval `(Y, Y ^ exp lambda₀]`. -/
def primeWindow (lambda₀ Y : ℝ) : Finset Nat.Primes := by
  classical
  let S := Nat.primesLE ⌊Y ^ windowExponent lambda₀⌋₊
  exact (S.attach.image fun p => (⟨p.val, Nat.prime_of_mem_primesLE p.property⟩ :
    Nat.Primes)).filter fun p => Y < (p.val : ℝ)

/-- The sum of reciprocal primes in a finite set. -/
def reciprocalSum (P : Finset Nat.Primes) : ℝ := ∑ p ∈ P, (p.val : ℝ)⁻¹

/-- The number of distinct prime factors required of each centre divisor. -/
def productLength (Y : ℝ) : ℕ := ⌊Real.log Y⌋₊

/-- The subset of window primes that divide the profinite integer. -/
def dividingPrimes (P : Finset Nat.Primes) (z : ProfiniteInt) : Finset Nat.Primes := by
  classical
  exact P.filter fun p => 1 ≤ CodingWeightSpec.valuation p z

def divisibilityCount (P : Finset Nat.Primes) (z : ProfiniteInt) : ℕ :=
  (dividingPrimes P z).card

/-- The product of a finite set of distinct primes, as a positive integer. -/
def primeProduct (S : Finset Nat.Primes) : ℕ+ :=
  ⟨∏ p ∈ S, p.val, Finset.prod_pos fun p _ => p.property.pos⟩

/-- All products of exactly `K` distinct window primes in `[T₀, 5*T₀/4]`. -/
def divisorSet (P : Finset Nat.Primes) (K : ℕ) (T₀ : ℝ) : Finset ℕ+ := by
  classical
  exact ((P.powersetCard K).image primeProduct).filter
    fun e => (↑(e : ℕ) : ℝ) ∈ Set.Icc T₀ (5 * T₀ / 4)

/-- The unnormalized reciprocal mass of the centre divisors. -/
def reciprocalMass (E : Finset ℕ+) : ℝ := ∑ e ∈ E, ((e : ℕ) : ℝ)⁻¹

/-- Reciprocal weighting on the centre divisors, normalized by their total mass. -/
def divisorLaw (E : Finset ℕ+) (hm : 0 < reciprocalMass E) : CodingWeightSpec.DivisorLaw := by
  classical
  let f (e : ℕ+) : ℝ := if e ∈ E then 1 / (((e : ℕ) : ℝ) * reciprocalMass E) else 0
  have hf (e : ℕ+) : f e ≠ 0 → e ∈ E := by
    intro h
    by_contra he
    exact h (ite_eq_right he)
  let mass := Finsupp.onFinset E f hf
  refine ⟨mass, ?_, ?_⟩
  · intro e
    change 0 ≤ f e
    unfold f
    split
    · positivity
    · exact le_rfl
  · rw [Finset.sum_subset Finsupp.support_onFinset_subset
      (fun e _ he => Finsupp.notMem_support_iff.mp he)]
    change ∑ e ∈ E, f e = 1
    calc
      ∑ e ∈ E, f e = ∑ e ∈ E, ((e : ℕ) : ℝ)⁻¹ / reciprocalMass E := by
        apply Finset.sum_congr rfl
        intro e he
        simp [f, he, div_eq_mul_inv, mul_inv_rev, mul_comm]
      _ = 1 := by rw [← Finset.sum_div, ← reciprocalMass, div_self (ne_of_gt hm)]

theorem valuation_ge_one_iff_local (p : Nat.Primes) (z : ProfiniteInt) :
    1 ≤ CodingWeightSpec.valuation p z ↔
      LocalUniformity.Compatible.residue p.val 1 (z p) = 0 := by
  change (1 : WithTop ℤ) ≤ Padic.addValuation ((z p : PrimeIntegers p) : ℚ_[p.val]) ↔
    z p ∈ RingHom.ker (PadicInt.toZModPow 1)
  rw [PadicInt.ker_toZModPow]
  by_cases hz : z p = 0
  · rw [hz]
    simp [Padic.addValuation.map_zero]
  have hz' : ((z p : PrimeIntegers p) : ℚ_[p.val]) ≠ 0 := by simpa using hz
  rw [Padic.addValuation.apply hz', PadicInt.valuation_coe,
    PadicInt.mem_span_pow_iff_le_valuation _ hz]
  exact_mod_cast (Iff.rfl : 1 ≤ (z p).valuation ↔ 1 ≤ (z p).valuation)

private theorem measurableSet_prime (p : Nat.Primes) :
    MeasurableSet {z : ProfiniteInt | 1 ≤ CodingWeightSpec.valuation p z} := by
  simp only [valuation_ge_one_iff_local]
  have hclosed : IsClosed {z : ProfiniteInt | ‖z p‖ ≤ (p.val : ℝ) ^ (-(1 : ℤ))} :=
    isClosed_le (continuous_norm.comp (continuous_apply p)) continuous_const
  convert hclosed.measurableSet using 1
  ext z
  change z p ∈ RingHom.ker (PadicInt.toZModPow 1) ↔ ‖z p‖ ≤ (p.val : ℝ) ^ (-(1 : ℤ))
  rw [PadicInt.ker_toZModPow]
  exact (PadicInt.norm_le_pow_iff_mem_span_pow (z p) 1).symm

private theorem measurable_divisibilityCount (P : Finset Nat.Primes) :
    Measurable (divisibilityCount P) := by
  classical
  have heq : divisibilityCount P =
      fun z => ∑ p ∈ P, if 1 ≤ CodingWeightSpec.valuation p z then (1 : ℕ) else 0 := by
    funext z
    simp [divisibilityCount, dividingPrimes]
  rw [heq]
  exact Finset.measurable_sum P fun p _ =>
    Measurable.ite (measurableSet_prime p) measurable_const measurable_const

/-- The indicator that at most `b` of the window primes divide the argument. -/
def cutoff (P : Finset Nat.Primes) (b : ℕ) : CodingWeightSpec.Cutoff P := by
  classical
  refine ⟨fun z => if divisibilityCount P z ≤ b then 1 else 0, ?_, ?_, ?_⟩
  · exact Measurable.ite (measurableSet_le (measurable_divisibilityCount P) measurable_const)
      measurable_const measurable_const
  · intro z
    split <;> simp
  · intro z t h
    have hcount : divisibilityCount P z = divisibilityCount P t := by
      unfold divisibilityCount dividingPrimes
      apply congrArg Finset.card
      apply Finset.filter_congr
      intro p hp
      rw [h p hp]
    rw [hcount]

/-- The centre divisors that divide `z` and pass the cutoff after division. -/
def eligibleDivisors (E : Finset ℕ+) (P : Finset Nat.Primes) (b : ℕ) (z : ProfiniteInt) :
    Finset ℕ+ := by
  classical
  exact E.filter fun e =>
    letI : NeZero (e : ℕ) := ⟨e.ne_zero⟩
    ProfiniteInt.Divides (e : ℕ) z ∧ (cutoff P b).toFun (CodingWeightSpec.quotient e z) = 1

def eligibleCount (E : Finset ℕ+) (P : Finset Nat.Primes) (b : ℕ) (z : ProfiniteInt) : ℕ :=
  (eligibleDivisors E P b z).card

/-- The centre weight, expressed as the eligible count divided by reciprocal mass. -/
def centreWeight (E : Finset ℕ+) (P : Finset Nat.Primes) (b : ℕ) (z : ProfiniteInt) : ℝ :=
  (eligibleCount E P b z : ℝ) / reciprocalMass E

def weightCap (E : Finset ℕ+) (K b : ℕ) : ℝ :=
  max 1 ((Nat.choose (K + b) K : ℝ) / reciprocalMass E)

def windowExponentType := ℝ → ℝ
def cutoffCountType := ℝ → ℕ
def extraCountType := ℝ → ℕ
def primeWindowType := ℝ → ℝ → Finset Nat.Primes
def reciprocalSumType := Finset Nat.Primes → ℝ
def productLengthType := ℝ → ℕ
def dividingPrimesType := Finset Nat.Primes → ProfiniteInt → Finset Nat.Primes
def divisibilityCountType := Finset Nat.Primes → ProfiniteInt → ℕ
def primeProductType := Finset Nat.Primes → ℕ+
def divisorSetType := Finset Nat.Primes → ℕ → ℝ → Finset ℕ+
def reciprocalMassType := Finset ℕ+ → ℝ
def divisorLawType := ∀ E : Finset ℕ+, 0 < reciprocalMass E → CodingWeightSpec.DivisorLaw
def cutoffType := ∀ P : Finset Nat.Primes, ℕ → CodingWeightSpec.Cutoff P
def eligibleDivisorsType := Finset ℕ+ → Finset Nat.Primes → ℕ → ProfiniteInt → Finset ℕ+
def eligibleCountType := Finset ℕ+ → Finset Nat.Primes → ℕ → ProfiniteInt → ℕ
def centreWeightType := Finset ℕ+ → Finset Nat.Primes → ℕ → ProfiniteInt → ℝ
def weightCapType := Finset ℕ+ → ℕ → ℕ → ℝ

def memPrimeWindowStatement : Prop :=
  ∀ (lambda₀ Y : ℝ) (p : Nat.Primes),
    p ∈ primeWindow lambda₀ Y ↔ Y < (p.val : ℝ) ∧ (p.val : ℝ) ≤ Y ^ windowExponent lambda₀

def memDividingPrimesStatement : Prop :=
  ∀ (P : Finset Nat.Primes) (z : ProfiniteInt) (p : Nat.Primes),
    letI : NeZero p.val := ⟨p.property.ne_zero⟩
    p ∈ dividingPrimes P z ↔ p ∈ P ∧ ProfiniteInt.Divides p.val z

def memDivisorSetStatement : Prop :=
  ∀ (P : Finset Nat.Primes) (K : ℕ) (T₀ : ℝ) (e : ℕ+),
    e ∈ divisorSet P K T₀ ↔
      (↑(e : ℕ) : ℝ) ∈ Set.Icc T₀ (5 * T₀ / 4) ∧
        ∃ S : Finset Nat.Primes, S ⊆ P ∧ S.card = K ∧ primeProduct S = e

def divisorLawMassStatement : Prop :=
  ∀ (E : Finset ℕ+) (hm : 0 < reciprocalMass E) (e : ℕ+),
    (divisorLaw E hm).mass e =
      if e ∈ E then 1 / (((e : ℕ) : ℝ) * reciprocalMass E) else 0

def divisorLawSupportStatement : Prop :=
  ∀ (E : Finset ℕ+) (hm : 0 < reciprocalMass E), (divisorLaw E hm).mass.support = E

def divisorLawUsesPrimesStatement : Prop :=
  ∀ (P : Finset Nat.Primes) (K : ℕ) (T₀ : ℝ)
    (hm : 0 < reciprocalMass (divisorSet P K T₀)),
    (divisorLaw (divisorSet P K T₀) hm).usesPrimes P

def centreWeightEqWeightStatement : Prop :=
  ∀ (E : Finset ℕ+) (hm : 0 < reciprocalMass E) (P : Finset Nat.Primes) (b : ℕ)
    (z : ProfiniteInt),
    centreWeight E P b z = CodingWeightSpec.weight (divisorLaw E hm) (cutoff P b) z

end

end OrdinaryV89.AffineCentreSpec
