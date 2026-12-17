import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.PartitionCounts
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ShiftLaws

open Filter MeasureTheory Set
open scoped Topology

namespace ComplexShiftLimits.LargeFactorsSpec

open ShiftLimits.ListsSpec ShiftLimits.BinLawsSpec ShiftLimits.BinIntensitySpec
open ShiftSpec NoiseSpec

noncomputable section

/-- The decreasing list with one entry for each distinct prime divisor. -/
def distinctFactorLengths (N n : ℕ) : LengthSequence :=
  rankedLengths fun p => if p ∈ n.primeFactors then piece N p else 0

/-- The choice of whether to retain repeated factors. -/
def factorLengths (multiplicities : Bool) (N n : ℕ) : LengthSequence :=
  if multiplicities then primeFactorLengthsAt N n else distinctFactorLengths N n

/-- The ranked, zero-padded list in the closed interval `[δ,1]`.
For samples within the prefix the upper endpoint is automatic. -/
def closedFactorLengths (multiplicities : Bool) (δ : ℝ) (N n : ℕ) : LengthSequence :=
  let a := factorLengths multiplicities N n
  if n ≤ N then PartitionCountsSpec.truncateLengthsClosed δ a
  else rankedLengths fun i => if a i ∈ Icc δ 1 then a i else 0

/-- A one-site law with common denominator determined by the unshifted cutoff. -/
def siteLaw {E : Type*} [MeasurableSpace E] (F : Positive → ℤ → E)
    (N : Positive) (h : ℤ) : ProbabilityMeasure E :=
  (uniformPrefix N).map fun n : ℕ => F N ((n : ℤ) + h)

def stepPhase (K : PartSize → Circle) (N : Positive) : Phase :=
  ofPrimeValues fun p => if p ≤ (N : ℕ) then extendMark K (piece N p) else 1

abbrev distinctFactorLengthsType := type_of% @distinctFactorLengths
abbrev factorLengthsType := type_of% @factorLengths
abbrev closedFactorLengthsType := type_of% @closedFactorLengths
abbrev siteLawType := type_of% @siteLaw
abbrev stepPhaseType := type_of% @stepPhase

def closedLargeFactorsStatement : Prop :=
  ∀ (multiplicities : Bool) (h : ℤ) (δ : ℝ), 0 < δ →
    Tendsto (fun N => siteLaw (fun M m => closedFactorLengths multiplicities δ M m.toNat) N h)
      atTop (𝓝 (NoiseSpec.poissonDirichletOne.map (PartitionCountsSpec.truncateLengthsClosed δ)))

/-- Every joint point mass for finitely many disjoint intervals away from zero,
with either choice permitted at either endpoint. -/
def largeFactorCountsStatement : Prop :=
  ∀ (multiplicities : Bool) (h : ℤ) (δ : ℝ) (r : ℕ) (B : Fin r → Set ℝ),
    0 < δ → δ < 1 → IsBinning δ B → ∀ x : Fin r → ℕ,
    Tendsto (fun N => (siteLaw (fun M m => stickBinCounts B
      (factorLengths multiplicities M m.toNat)) N h : Measure (Fin r → ℕ)).real {x})
      atTop (𝓝 (stickPointMass B x))

/-- Joint counts also converge for a finite family of possibly overlapping intervals. -/
def intervalFactorCountsStatement : Prop :=
  ∀ (multiplicities : Bool) (h : ℤ) (δ : ℝ) (r : ℕ) (B : Fin r → Set ℝ),
    0 < δ → δ < 1 →
    (∀ j, B j ⊆ Ioc δ 1 ∧ ∃ a b : ℝ,
      B j = Icc a b ∨ B j = Ico a b ∨ B j = Ioc a b ∨ B j = Ioo a b) →
    ∀ x : Fin r → ℕ,
    Tendsto (fun N => (siteLaw (fun M m => stickBinCounts B
      (factorLengths multiplicities M m.toNat)) N h : Measure (Fin r → ℕ)).real {x})
      atTop (𝓝 (stickPointMass B x))

/-- A repetition in the closed retained range, including on shifted samples. -/
def repeatedRetained (δ : ℝ) (N : Positive) (m : ℤ) : Prop :=
  0 < m ∧ ∃ p ∈ m.toNat.primeFactors, piece N p ∈ Icc δ 1 ∧ p ^ 2 ∣ m.toNat

def repetitionBoundStatement : Prop :=
  ∀ (δ : ℝ) (N : Positive) (h : ℤ), 0 < δ →
    (uniformPrefix N : Measure ℕ).real {n | repeatedRetained δ N ((n : ℤ) + h)} ≤
      (∑ p ∈ ((Finset.range ((N : ℕ) + 1)).filter
        (fun p : ℕ => p.Prime ∧ (N : ℝ) ^ δ ≤ (p : ℝ))), ((p : ℝ) ^ 2)⁻¹) +
      2 * (h.natAbs : ℝ) / (N : ℝ)

def repeatedRetainedLimitStatement : Prop :=
  ∀ (h : ℤ) (δ : ℝ), 0 < δ →
    Tendsto (fun N : Positive => (uniformPrefix N : Measure ℕ).real
      {n | repeatedRetained δ N ((n : ℤ) + h)}) atTop (𝓝 0)

/-- On the same shifted sample the two retained lists differ with vanishing probability. -/
def closedFactorLengthsAgreeStatement : Prop :=
  ∀ (h : ℤ) (δ : ℝ), 0 < δ →
    Tendsto (fun N : Positive => (uniformPrefix N : Measure ℕ).real {n |
      closedFactorLengths true δ N ((n : ℤ) + h).toNat ≠
        closedFactorLengths false δ N ((n : ℤ) + h).toNat}) atTop (𝓝 0)

def stepPhaseLimitStatement : Prop :=
  ∀ (K : PartSize → Circle), IsIntervalStepMark K → ∀ h : ℤ,
    Tendsto (fun N => siteLaw (fun M m => (stepPhase K M).circleExtend m) N h)
      atTop (𝓝 (stepNoiseLaw K))

/-- Changing the step values at finitely many endpoints does not change the limiting law. -/
def stepEndpointInvariantStatement : Prop :=
  ∀ (K L : PartSize → Circle), IsIntervalStepMark K → IsIntervalStepMark L →
    ∀ cuts : Finset ℝ, (∀ x : PartSize, (x : ℝ) ∉ cuts → K x = L x) →
      stepNoiseLaw K = stepNoiseLaw L

end

end ComplexShiftLimits.LargeFactorsSpec
