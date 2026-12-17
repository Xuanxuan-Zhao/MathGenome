import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ShiftLaw
import Mathlib.Data.Rat.Cast.CharZero

open MeasureTheory

namespace ArithmeticShiftLaws.ScaleReadingsSpec

noncomputable section

/-- The original positive denominator is the divisibility gate. -/
def scaleReading {E : Type*} [Zero E] (c d : ℕ+) (row : ℕ → E) : ℕ → E :=
  ShiftLawSpec.divisibilityLift d (if (c : ℕ) = 1 then row else fun k => row ((c : ℕ) * k))

/-- The default is applied to the entire reading at a nonpositive argument. -/
def signedScaleReading {E : Type*} [Zero E] (default : E) (c d : ℕ+)
    (row : ℕ → E) : ℤ → E :=
  CoreSpec.signedExtension default (scaleReading c d row)

/-- All ordered pairs of positive scales are observed from the same argument. -/
def scaleReadings {E : Type*} [Zero E] (row : ℕ → E) (n : ℕ) (c d : ℕ+) : E :=
  scaleReading c d row n

/-- Arbitrary varying linear maps of one fixed representing map, with fixed output dimension.
Multiplicativity of the representing map is a hypothesis on applications of this construction. -/
def linearScaleReadings {A : Type*} [CommRing A] [Algebra ℂ A]
    {r : ℕ} (V : ℕ → A) (L : ℕ → A →ₗ[ℂ] (Fin r → ℂ))
    (i n : ℕ) (c d : ℕ+) : Fin r → ℂ :=
  scaleReadings (CoreSpec.observe V (L i)) n c d

/-- A single draw supplies all scales and all integer shifts. The alphabet can itself be a
finite product of observation spaces. -/
def scaleEmpiricalLaw {E : Type*} [Zero E] [MeasurableSpace E]
    (default : ℕ+ → ℕ+ → E) (row : ℕ → E) (N : ℕ+) :
    ShiftLawSpec.ProcessLaw (ℕ+ → ℕ+ → E) :=
  ShiftLawSpec.ordinaryEmpiricalLaw default (scaleReadings row) N

def primitiveSlope (s : ℚ) : ℕ+ := ⟨s.den, s.den_pos⟩

def primitiveIntercept (s : ℚ) : ℤ := s.num

/-- The affine form with slope equal to the positive reduced denominator. -/
def primitiveArgument (s : ℚ) (n : ℤ) : ℤ :=
  ((primitiveSlope s : ℕ) : ℤ) * n + primitiveIntercept s

/-- Encode an integral intercept by a shift and a half-open offset in the shared affine type. -/
def primitiveShift (s : ℚ) : ℤ := primitiveIntercept s / (primitiveSlope s : ℕ)

def primitiveAffineForm (s : ℚ) : ShiftLawSpec.AffineForm :=
  ⟨primitiveSlope s, ⟨(primitiveIntercept s % (primitiveSlope s : ℕ)).toNat,
    (Int.toNat_lt_of_ne_zero (primitiveSlope s).ne_zero).2
      (Int.emod_lt_of_pos _ (Int.natCast_pos.mpr (primitiveSlope s).pos))⟩⟩

def primitiveResidue (s : ℚ) (Z : ResidueSpecs.profiniteIntValue) :
    ResidueSpecs.profiniteIntValue :=
  ResidueSpecs.translateValue (primitiveIntercept s) ((primitiveSlope s : ℕ) • Z)

def primitivePosition (s : ℚ) (U : ℝ) : ℝ :=
  ((primitiveSlope s : ℕ) : ℝ) * U

/-- All scale readings at a primitive rational position use that position's argument. -/
def primitiveReading {E : Type*} [Zero E] (default : E) (row : ℕ → E)
    (s : ℚ) (c d : ℕ+) (n : ℤ) : E :=
  signedScaleReading default c d row (primitiveArgument s n)

/-- The simultaneous rational readings with the common centre residue and position. -/
def primitiveEmpiricalLaw {E : Type*} [Zero E] [MeasurableSpace E]
    (default : ℚ → ℕ+ → ℕ+ → E) (row : ℕ → E) (N : ℕ+) :
    ProbabilityMeasure (ResidueSpecs.profiniteIntValue × ℝ × (ℚ → ℕ+ → ℕ+ → E)) :=
  (CoreSpec.uniformPrefix N.val N.pos).map fun n =>
    (ResidueSpecs.diagonalValue n, (n : ℝ) / (N : ℕ),
      fun s c d => primitiveReading (default s c d) row s c d n)

def scaleReading_oneStatement.{u} : Prop :=
  ∀ {E : Type u} [Zero E] (d : ℕ+) (row : ℕ → E),
    scaleReading 1 d row = ShiftLawSpec.divisibilityLift d row

def scaleReading_eqStatement.{u} : Prop :=
  ∀ {E : Type u} [Zero E] (row : ℕ → E) (c d : ℕ+) (n : ℕ),
    scaleReading c d row n =
      if (d : ℕ) ∣ n then row ((c : ℕ) * n / (d : ℕ)) else 0

def primitiveReducedStatement : Prop :=
  ∀ s : ℚ, (primitiveIntercept s).natAbs.Coprime (primitiveSlope s : ℕ) ∧
    (primitiveIntercept s : ℚ) / ((primitiveSlope s : ℕ) : ℚ) = s

def primitiveArgument_eq_affineArgumentStatement : Prop :=
  ∀ (s : ℚ) (n : ℤ),
    primitiveArgument s n =
      ShiftLawSpec.affineArgument (primitiveAffineForm s) (n + primitiveShift s)

def primitiveRationalPositionStatement : Prop :=
  ∀ s : ℚ, ShiftLawSpec.rationalPosition (primitiveShift s) (primitiveAffineForm s) = s

set_option linter.checkUnivs false

abbrev scaleReadingType := type_of% @scaleReading
abbrev signedScaleReadingType := type_of% @signedScaleReading
abbrev scaleReadingsType := type_of% @scaleReadings
abbrev linearScaleReadingsType := type_of% @linearScaleReadings
abbrev scaleEmpiricalLawType := type_of% @scaleEmpiricalLaw
abbrev primitiveSlopeType := type_of% @primitiveSlope
abbrev primitiveInterceptType := type_of% @primitiveIntercept
abbrev primitiveArgumentType := type_of% @primitiveArgument
abbrev primitiveShiftType := type_of% @primitiveShift
abbrev primitiveAffineFormType := type_of% @primitiveAffineForm
abbrev primitiveResidueType := type_of% @primitiveResidue
abbrev primitivePositionType := type_of% @primitivePosition
abbrev primitiveReadingType := type_of% @primitiveReading
abbrev primitiveEmpiricalLawType := type_of% @primitiveEmpiricalLaw

end

end ArithmeticShiftLaws.ScaleReadingsSpec
