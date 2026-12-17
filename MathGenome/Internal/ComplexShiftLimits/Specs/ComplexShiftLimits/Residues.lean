import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Shift
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApResidues
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

open Filter MeasureTheory
open scoped BigOperators Topology

namespace ComplexShiftLimits.ResidueSpec

noncomputable section

abbrev ProfiniteInt := OrdinaryV89.ProfiniteInt
abbrev residueHaar := OrdinaryV89.ProfiniteInt.haar
abbrev residue := OrdinaryV89.ProfiniteInt.residue

def diagonal (n : ℤ) : ProfiniteInt := n

def translate (h : ℤ) (z : ProfiniteInt) : ProfiniteInt := z + diagonal h

/-- Digit at position `k`, counting from the least significant digit at zero. -/
def digit (p : Nat.Primes) (k : ℕ) (z : ProfiniteInt) : ZMod p.val :=
  ((LocalUniformity.Compatible.residue p.val (k + 1) (z p)).val / p.val ^ k : ℕ)

abbrev ModelCharacter := LocalUniformity.ModelCharacter
abbrev characterStar := ShiftLimits.Phase.characterStar

/-- The number of initial zero digits, with value infinity at the zero local coordinate. -/
def extendedValuation (p : Nat.Primes) (z : ProfiniteInt) : WithTop ℤ :=
  LocalUniformity.Compatible.valuation p.val (z p)

/-- The finite-valued representative used for centred sums and stripping.
Its value at the zero local coordinate is zero. -/
def valuation (p : Nat.Primes) (z : ProfiniteInt) : ℕ := (z p).valuation

/-- Divide in every local field and return to the integral ring. The zero
fallback is outside the domain of integral division in that coordinate. -/
def divideLocal (p : Nat.Primes) (m : ℕ) (x : OrdinaryV89.PrimeIntegers p) :
    OrdinaryV89.PrimeIntegers p :=
  let y : ℚ_[p.val] := (x : ℚ_[p.val]) / (m : ℚ_[p.val])
  if hy : ‖y‖ ≤ 1 then Padic.lift y hy else 0

/-- Strip the entire power of `p`: divide out the initial zero digits at `p`
and multiply by the inverse of that power at every other prime. -/
def stripPrime (p : Nat.Primes) (z : ProfiniteInt) : ProfiniteInt :=
  fun r => divideLocal r (p.val ^ valuation p z) (z r)

def conductorPart (χ : ModelCharacter) (z : ProfiniteInt) : ℕ :=
  ∏ p : (χ.level : ℕ).primeFactors,
    p.val ^ valuation (OrdinaryV89.ProfiniteInt.primeIndex p) z

/-- Remove all conductor-prime powers using their product as divisor. -/
def stripConductor (χ : ModelCharacter) (z : ProfiniteInt) : ProfiniteInt :=
  fun p => divideLocal p (conductorPart χ z) (z p)

/-- Evaluate the primitive character on the stripped conductor residue. The
value on an exceptional nonunit is fixed to one. -/
def localCharacter (χ : ModelCharacter) (z : ProfiniteInt) : Circle :=
  letI : NeZero (χ.level : ℕ) := ⟨χ.level.ne_zero⟩
  let r := residue (χ.level : ℕ) (stripConductor χ z)
  if hr : IsUnit r then
    ⟨χ.character r, (mem_sphere_zero_iff_norm).2
      (by rw [← hr.unit_spec]; exact χ.character.unit_norm_eq_one hr.unit)⟩
  else 1

def principalAngle (w : ShiftSpec.Phase) (p : Nat.Primes) : ℝ :=
  Complex.arg (w p.val : ℂ)

def phaseOfAngles (a : Nat.Primes → ℝ) : ShiftSpec.Phase :=
  ShiftSpec.ofPrimeValues fun p => if hp : p.Prime then Circle.exp (a ⟨p, hp⟩) else 1

def SquareSummablePrimeWeights (a : Nat.Primes → ℝ) : Prop :=
  Summable (fun p : Nat.Primes => (a p) ^ 2 / (p.val : ℝ))

def AdmissiblePhase (w : ShiftSpec.Phase) : Prop :=
  SquareSummablePrimeWeights (principalAngle w)

def primesThrough (N : ℕ) : Finset Nat.Primes :=
  (Finset.range (N + 1)).subtype Nat.Prime

def valuationMean (p : Nat.Primes) : ℝ := 1 / ((p.val : ℝ) - 1)

def centreRotation (w : ShiftSpec.Phase) (N : ℕ) : Circle :=
  Circle.exp (∑ p ∈ primesThrough N, principalAngle w p * valuationMean p)

def centredPrimeSum (a : Nat.Primes → ℝ) (N : ℕ) (z : ProfiniteInt) : ℝ :=
  ∑ p ∈ primesThrough N, a p * ((valuation p z : ℝ) - valuationMean p)

open Classical in
/-- A Borel version of the limit in probability. Existence for square-summable
prime weights follows from the centred-series (L²) theorem. -/
def centredSeries (a : Nat.Primes → ℝ) : ProfiniteInt → ℝ :=
  if h : ∃ f : ProfiniteInt → ℝ, Measurable f ∧
      TendstoInMeasure residueHaar (centredPrimeSum a) atTop f then h.choose else fun _ => 0

def localFactor (χ : ModelCharacter) (w : ShiftSpec.Phase) (z : ProfiniteInt) : Circle :=
  localCharacter χ z * Circle.exp (centredSeries (principalAngle w) z)

def localFactorPath (χ : ModelCharacter) (w : ShiftSpec.Phase) (z : ProfiniteInt) :
    ShiftSpec.Path Circle :=
  fun h => localFactor χ w (translate h z)

/-- A tuple of observed rows with just one residue mark and one position mark. -/
def markedJointEmpiricalLaw {ι : Type*} {E : ι → Type*} [∀ i, One (E i)]
    [∀ i, MeasurableSpace (E i)] (f : ∀ i, ShiftSpec.Positive → E i)
    (N : ShiftSpec.Positive) : ShiftSpec.MarkedLaw (∀ i, E i) :=
  ShiftSpec.markedEmpiricalLaw (ShiftSpec.jointRow f) N

def extendedValuationAtZeroStatement : Prop :=
  ∀ (p : Nat.Primes) (z : ProfiniteInt), z p = 0 → extendedValuation p z = ⊤

def extendedValuationOfNonzeroStatement : Prop :=
  ∀ (p : Nat.Primes) (z : ProfiniteInt), z p ≠ 0 →
    extendedValuation p z = ((valuation p z : ℤ) : WithTop ℤ)

def leExtendedValuationIffResidueZeroStatement : Prop :=
  ∀ (p : Nat.Primes) (z : ProfiniteInt) (j : ℕ),
    (j : WithTop ℤ) ≤ extendedValuation p z ↔ residue (p.val ^ j) z = 0

def measurableDigitStatement : Prop := ∀ p k, Measurable (digit p k)
def measurableValuationStatement : Prop := ∀ p, Measurable (valuation p)
def measurableStripPrimeStatement : Prop := ∀ p, Measurable (stripPrime p)
def measurableStripConductorStatement : Prop := ∀ χ, Measurable (stripConductor χ)
def measurableLocalCharacterStatement : Prop := ∀ χ, Measurable (localCharacter χ)

def divideLocalOfMulStatement : Prop :=
  ∀ (p : Nat.Primes) {m : ℕ}, m ≠ 0 → ∀ x : OrdinaryV89.PrimeIntegers p,
    divideLocal p m (x * (m : OrdinaryV89.PrimeIntegers p)) = x

def principalAngleSpecStatement : Prop :=
  ∀ w p, principalAngle w p ∈ Set.Ioc (-Real.pi) Real.pi ∧
    Circle.exp (principalAngle w p) = w p.val

def measurableCentredPrimeSumStatement : Prop :=
  ∀ a N, Measurable (centredPrimeSum a N)

def measurableCentredSeriesStatement : Prop := ∀ a, Measurable (centredSeries a)

open Classical in
def centredSeriesLimitStatement : Prop :=
  ∀ a, (∃ f : ProfiniteInt → ℝ, Measurable f ∧
      TendstoInMeasure residueHaar (centredPrimeSum a) atTop f) →
    TendstoInMeasure residueHaar (centredPrimeSum a) atTop (centredSeries a)

def measurableLocalFactorPathStatement : Prop := ∀ χ w, Measurable (localFactorPath χ w)

abbrev ProfiniteIntType := type_of% @ProfiniteInt
abbrev residueHaarType := type_of% @residueHaar
abbrev residueType := type_of% @residue
abbrev diagonalType := type_of% @diagonal
abbrev translateType := type_of% @translate
abbrev digitType := type_of% @digit
abbrev ModelCharacterType := type_of% @ModelCharacter
abbrev characterStarType := type_of% @characterStar
abbrev extendedValuationType := type_of% @extendedValuation
abbrev valuationType := type_of% @valuation
abbrev divideLocalType := type_of% @divideLocal
abbrev stripPrimeType := type_of% @stripPrime
abbrev conductorPartType := type_of% @conductorPart
abbrev stripConductorType := type_of% @stripConductor
abbrev localCharacterType := type_of% @localCharacter
abbrev principalAngleType := type_of% @principalAngle
abbrev phaseOfAnglesType := type_of% @phaseOfAngles
abbrev SquareSummablePrimeWeightsType := type_of% @SquareSummablePrimeWeights
abbrev AdmissiblePhaseType := type_of% @AdmissiblePhase
abbrev primesThroughType := type_of% @primesThrough
abbrev valuationMeanType := type_of% @valuationMean
abbrev centreRotationType := type_of% @centreRotation
abbrev centredPrimeSumType := type_of% @centredPrimeSum
abbrev centredSeriesType := type_of% @centredSeries
abbrev localFactorType := type_of% @localFactor
abbrev localFactorPathType := type_of% @localFactorPath
abbrev markedJointEmpiricalLawType := type_of% @markedJointEmpiricalLaw

end
end ComplexShiftLimits.ResidueSpec
