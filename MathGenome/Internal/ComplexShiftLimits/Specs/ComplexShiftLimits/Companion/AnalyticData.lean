import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Residues
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.CubeWindows
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.SimultaneousModel

open LocalUniformity MeasureTheory
open scoped BigOperators

namespace ComplexShiftLimits.Companion.AnalyticDataSpec

noncomputable section

/-- The completed primitive twist, with character values changed to one
at the conductor primes before taking the completely multiplicative extension. -/
def twistPhase (χ : ResidueSpec.ModelCharacter) (t : ℝ) : ShiftSpec.Phase :=
  ResidueSpec.characterStar χ * ShiftSpec.twist t

/-- The full squared prime distance at a real cutoff. -/
def primeDistance (Y : ℝ) (f g : ShiftSpec.Phase) : ℝ :=
  ShiftSpec.delta (Nat.floor Y) f g

/-- Divide by the dyadic interval length, using actual integer cubes within each window. -/
def meanLocalGowers (s : ℕ) (b : ArithmeticSequence) (X H : ℝ) : ℝ :=
  (∫ x in Set.Icc X (2 * X), CubeWindowsSpec.intervalGowersValue s ⟨x, H⟩
    (zeroExtend b) ∂volume) / X

def logLog (X : ℝ) : ℝ := Real.log (Real.log X)

def roughCutoff (X : ℝ) : ℝ := Real.exp (logLog X ^ 2)

def height (X : ℝ) : ℝ := Real.rpow X (logLog X)

def modelUpper (X : ℝ) : ℝ := X * Real.exp (logLog X ^ 5)

abbrev ModelPair := LocalUniformity.ModelPair

def AdmissiblePair (X : ℝ) (a : ModelPair) : Prop :=
  (a.xi.character.conductor : ℝ) ≤ Real.sqrt (roughCutoff X) ∧ |a.tau| ≤ height X

def objective (f : ArithmeticSequence) (X : ℝ) (ξ : ResidueSpec.ModelCharacter)
    (t : ℝ) : ℝ :=
  ‖roughDirichletSeries (roughCutoff X) (completeExtension f) ξ.character
    ((1 + (1 / Real.log (modelUpper X) : ℝ) : ℝ) + (t : ℂ) * Complex.I)‖

abbrev IsChoice := LocalUniformity.ModelSpec.IsChoice
abbrev coefficient := LocalUniformity.ModelSpec.coefficient
abbrev model := LocalUniformity.ModelSpec.model

def remainder (f : ArithmeticSequence) (X : ℝ) (a : ModelPair) : ArithmeticSequence :=
  fun n => f n - coefficient f X a * model f X a n

/-- This is the squared-norm convention on the rough primes. -/
def roughPrimeDistance (X : ℝ) (f g : ArithmeticSequence) : ℝ :=
  ∑ p ∈ (primesUpTo X).filter (fun p : ℕ => roughCutoff X < (p : ℝ)),
    ‖f p - g p‖ ^ 2 / (p : ℝ)

def roughDistance (X : ℝ) (f : ArithmeticSequence) (a : ModelPair) : ℝ :=
  roughPrimeDistance X f (characterTwist a.xi.character a.tau)

def roughPairDistance (X : ℝ) (a b : ModelPair) : ℝ :=
  roughDistance X (characterTwist a.xi.character a.tau) b

abbrev TieRule := ShiftSpec.Phase → ℝ → ModelPair

/-- The selector takes only the input phase and scale. -/
def IsTieRule (select : TieRule) : Prop :=
  ∀ (f : ShiftSpec.Phase) (X : ℝ), ModelSpec.LargeScale X →
    IsChoice f.toArithmeticSequence X (select f X)

def tieRuleExistsStatement : Prop := ∃ select : TieRule, IsTieRule select

open Classical in
/-- On phase inputs the normalized rough sum uses the phase itself. -/
def phaseCoefficientStatement : Prop :=
  ∀ (f : ShiftSpec.Phase) (X : ℝ) (a : ModelPair),
    coefficient f.toArithmeticSequence X a =
      if |a.tau| ≤ height X / 2 then
        (∑ n ∈ (Finset.Icc 1 (Nat.floor (modelUpper X))).filter
            (fun n => n ∈ roughNumbers (roughCutoff X)),
          f.toArithmeticSequence n * conjugate (characterSequence a.xi.character n) *
            archimedeanTwist (-a.tau) n) /
          ((modelUpper X * roughDensity (roughCutoff X) : ℝ) : ℂ)
      else 0

abbrev twistPhaseType := type_of% @twistPhase
abbrev primeDistanceType := type_of% @primeDistance
abbrev meanLocalGowersType := type_of% @meanLocalGowers
abbrev realScaleType := ℝ → ℝ
abbrev modelPairType := Type
abbrev admissiblePairType := type_of% @AdmissiblePair
abbrev objectiveType := type_of% @objective
abbrev isChoiceType := type_of% @IsChoice
abbrev coefficientType := type_of% @coefficient
abbrev sequenceType := ArithmeticSequence → ℝ → ModelPair → ArithmeticSequence
abbrev roughPrimeDistanceType := type_of% @roughPrimeDistance
abbrev roughDistanceType := type_of% @roughDistance
abbrev roughPairDistanceType := type_of% @roughPairDistance
abbrev tieRuleType := Type
abbrev isTieRuleType := type_of% @IsTieRule

end

end ComplexShiftLimits.Companion.AnalyticDataSpec
