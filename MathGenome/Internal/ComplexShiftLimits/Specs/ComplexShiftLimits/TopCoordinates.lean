import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Shift
import Mathlib.RingTheory.Binomial

open scoped BigOperators

namespace ComplexShiftLimits.TopCoordinatesSpec
noncomputable section

/-- The multiplicative forward difference of a circle path with signed step `s`. -/
def phaseDifference (s : ℤ) (P : ShiftSpec.Path Circle) : ShiftSpec.Path Circle :=
  fun h => P (h + s) / P h

/-- The unit-step multiplicative difference. -/
def unitPhaseDifference : ShiftSpec.Path Circle → ShiftSpec.Path Circle :=
  phaseDifference 1

/-- The `n`-fold unit-step multiplicative difference. -/
def iteratedPhaseDifference (n : ℕ) : ShiftSpec.Path Circle → ShiftSpec.Path Circle :=
  unitPhaseDifference^[n]

/-- Degree at most `k` means that the next difference is the constant one path. -/
def IsPhasePolynomial (k : ℕ) (P : ShiftSpec.Path Circle) : Prop :=
  iteratedPhaseDifference (k + 1) P = 1

/-- The last difference read at zero. For a path of degree at most `k`, the
`k`-th difference is constant and this is its value. -/
def leadingDifference (k : ℕ) (P : ShiftSpec.Path Circle) : Circle :=
  iteratedPhaseDifference k P 0

/-- The binomial polynomial at any signed integer, with integer values. -/
abbrev signedBinomial (h : ℤ) (j : ℕ) : ℤ := Ring.choose h j

/-- The phase path with binomial coefficients indexed from zero through `k`. -/
def binomialPhase {k : ℕ} (A : Fin (k + 1) → Circle) : ShiftSpec.Path Circle :=
  fun h => ∏ j : Fin (k + 1), A j ^ signedBinomial h j.val

/-- The coefficient of the highest allowed binomial term. -/
def topCoefficient {k : ℕ} (A : Fin (k + 1) → Circle) : Circle :=
  A (Fin.last k)

/-- `Qₖ(t)` consists of the binomial paths whose last coefficient is `t`. -/
def phasePolynomialFiber (k : ℕ) (t : Circle) : Set (ShiftSpec.Path Circle) :=
  {P | ∃ A : Fin (k + 1) → Circle, topCoefficient A = t ∧ P = binomialPhase A}

abbrev phaseDifferenceType := type_of% @phaseDifference
abbrev unitPhaseDifferenceType := type_of% @unitPhaseDifference
abbrev iteratedPhaseDifferenceType := type_of% @iteratedPhaseDifference
abbrev IsPhasePolynomialType := type_of% @IsPhasePolynomial
abbrev leadingDifferenceType := type_of% @leadingDifference
abbrev signedBinomialType := type_of% @signedBinomial
abbrev binomialPhaseType := type_of% @binomialPhase
abbrev topCoefficientType := type_of% @topCoefficient
abbrev phasePolynomialFiberType := type_of% @phasePolynomialFiber

def binomialPhaseZeroStatement : Prop :=
  ∀ A : Fin 1 → Circle, binomialPhase (k := 0) A = fun _ => A 0

def phasePolynomialFiberZeroStatement : Prop :=
  ∀ t : Circle, phasePolynomialFiber 0 t = {fun _ => t}

end
end ComplexShiftLimits.TopCoordinatesSpec
