import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.CharacterPhase
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.Background

open Filter
open scoped Topology BigOperators

namespace ArithmeticShiftLaws.CharacterDataSpec

noncomputable section

open ComplexShiftLimits

/-- Integer characters of a tuple have finite support, even for countably many coordinates. -/
abbrev CharacterExponent (I : Type*) := I →₀ ℤ

/-- The same character can be evaluated on a phase row or on a tuple of site values. -/
def characterMonomial {I G : Type*} [CommGroup G]
    (f : I → G) (a : CharacterExponent I) : G :=
  a.prod (fun i k => f i ^ k)

/-- The positive-modulus comparison test at a single cutoff. -/
def ComparisonSucceeds (N : ℕ+) (f : CoreSpec.CompletePhase) (C : ℕ) : Prop :=
  1 ≤ C ∧ ∃ (q : ℕ+) (χ : DirichletCharacter ℂ (q : ℕ)) (t : ℝ),
    (q : ℕ) ≤ C ∧ |t| ≤ (C : ℝ) * ((N : ℕ) : ℝ) ^ C ∧
      CharacterPhaseSpec.primeDistance N
        (fun n => f n) (fun n => (CharacterPhaseSpec.characterStar χ * CharacterPhaseSpec.twist t) n)
        ≤ (C : ℝ)

def StabilizedComparisonTests {I : Type*} (N : ℕ → ℕ+)
    (f : ℕ → I → CoreSpec.CompletePhase) : Prop :=
  ∀ (a : CharacterExponent I) (C : ℕ), 1 ≤ C →
    (∀ᶠ j in atTop, ComparisonSucceeds (N j) (characterMonomial (f j) a) C) ∨
    (∀ᶠ j in atTop, ¬ ComparisonSucceeds (N j) (characterMonomial (f j) a) C)

/-- The underlying set of admissible exponents; its subgroup property uses the comparison bounds. -/
def admissibleExponents {I : Type*} (N : ℕ → ℕ+)
    (f : ℕ → I → CoreSpec.CompletePhase) : Set (CharacterExponent I) :=
  {a | ∃ C : ℕ, 1 ≤ C ∧
    ∀ᶠ j in atTop, ComparisonSucceeds (N j) (characterMonomial (f j) a) C}

/-- A fixed character, the row frequencies, and the completely multiplicative prime limit. -/
structure CharacterComparison where
  modulus : ℕ+
  character : DirichletCharacter ℂ (modulus : ℕ)
  frequency : ℕ → ℝ
  limitPhase : CoreSpec.CompletePhase

def comparisonPhase (d : CharacterComparison) (j : ℕ) : CoreSpec.CompletePhase :=
  CharacterPhaseSpec.characterStar d.character * CharacterPhaseSpec.twist (d.frequency j)

def comparisonQuotient (d : CharacterComparison) (f : ℕ → CoreSpec.CompletePhase)
    (j : ℕ) : CoreSpec.CompletePhase :=
  f j / comparisonPhase d j

/-- The fixed character witnesses a single bound eventually, and the quotients converge at primes. -/
def IsCharacterComparisonAlong (N : ℕ → ℕ+) (f : ℕ → CoreSpec.CompletePhase)
    (d : CharacterComparison) : Prop :=
  (∃ C : ℕ, 1 ≤ C ∧ (d.modulus : ℕ) ≤ C ∧
    ∀ᶠ j in atTop, |d.frequency j| ≤ (C : ℝ) * ((N j : ℕ) : ℝ) ^ C ∧
      CharacterPhaseSpec.primeDistance (N j) (fun n => f j n)
        (fun n => comparisonPhase d j n) ≤ (C : ℝ)) ∧
  ∀ p : Nat.Primes, Tendsto (fun j => comparisonQuotient d f j p.val) atTop (𝓝 (d.limitPhase p.val))

/-- The trivial comparison for the zero exponent. -/
def zeroCharacterComparison : CharacterComparison := ⟨1, 1, fun _ => 0, 1⟩

/-- A list can select all admissible exponents, just a basis, or any other subfamily. -/
def IsCharacterComparisonFamily {I J : Type*} (N : ℕ → ℕ+)
    (f : ℕ → I → CoreSpec.CompletePhase) (a : J → CharacterExponent I)
    (d : J → CharacterComparison) : Prop :=
  ∀ i, IsCharacterComparisonAlong N (fun j => characterMonomial (f j) (a i)) (d i) ∧
    (a i = 0 → d i = zeroCharacterComparison)

abbrev characterPrimeAngle := ResidueSpec.principalAngle

def residualPhase (d : CharacterComparison) (f : ℕ → CoreSpec.CompletePhase)
    (j : ℕ) : CoreSpec.CompletePhase :=
  comparisonQuotient d f j / d.limitPhase

abbrev characterCentreRotation := ResidueSpec.centreRotation

def HasCharacterCentreLimit (N : ℕ → ℕ+) (d : CharacterComparison) (c : Circle) : Prop :=
  Tendsto (fun j => characterCentreRotation d.limitPhase (N j)) atTop (𝓝 c)

def residualMean (N : ℕ+) (d : CharacterComparison) (f : ℕ → CoreSpec.CompletePhase)
    (j : ℕ) : ℂ :=
  CoreSpec.prefixAverage N (fun n => (residualPhase d f j n : ℂ))

def HasResidualMeanLimit (N : ℕ → ℕ+) (d : CharacterComparison)
    (f : ℕ → CoreSpec.CompletePhase) (m : ℂ) : Prop :=
  Tendsto (fun j => residualMean (N j) d f j) atTop (𝓝 m)

/-- Strip the valuation powers of every prime dividing the modulus. -/
def stripModulus (q : ℕ+) (z : ResidueSpecs.profiniteIntValue) : ResidueSpecs.profiniteIntValue :=
  let D := ∏ p : (q : ℕ).primeFactors,
    p.val ^ ResidueSpecs.valuationValue (OrdinaryV89.ProfiniteInt.primeIndex p) z
  fun p => ResidueSpec.divideLocal p D (z p)

/-- Read the completed character on the stripped residue, with a unit-circle default. -/
def profiniteCharacter (q : ℕ+) (χ : DirichletCharacter ℂ (q : ℕ))
    (z : ResidueSpecs.profiniteIntValue) : Circle :=
  let r := ResidueSpecs.residueValue (q : ℕ) (stripModulus q z)
  if hr : IsUnit r then
    ⟨χ r, (mem_sphere_zero_iff_norm).2
      (by rw [← hr.unit_spec]; exact χ.unit_norm_eq_one hr.unit)⟩
  else 1

open Classical in
/-- Use a Borel representative of the centred series, with the trivial phase identically zero. -/
def characterCentredSeries (w : CoreSpec.CompletePhase) : ResidueSpecs.profiniteIntValue → ℝ :=
  if w = 1 then fun _ => 0 else ResidueSpec.centredSeries (characterPrimeAngle w)

/-- The multiplier at one site, using the residue and the frequency value at that site. -/
def structuredCharacterValue (d : CharacterComparison) (c : Circle)
    (z : ResidueSpecs.profiniteIntValue) (T : Circle) : Circle :=
  c * profiniteCharacter d.modulus d.character z * T *
    Circle.exp (characterCentredSeries d.limitPhase z)

/-- Equation (Kprime), with one background coordinate for each selected comparison. -/
def structuredCharacterPath {J : Type*} (d : J → CharacterComparison) (c : J → Circle)
    (x : BackgroundSpec.Point J) (h : ℤ) (i : J) : Circle :=
  structuredCharacterValue (d i) (c i) (ResidueSpecs.translateValue h x.1) (x.2.2 h i)

def characterMonomial_evalStatement : Prop :=
  ∀ {I : Type*} (f : I → CoreSpec.CompletePhase) (a : CharacterExponent I) (n : ℕ),
    characterMonomial f a n = characterMonomial (fun i => f i n) a

def characterMonomial_zeroStatement : Prop :=
  ∀ {I G : Type*} [CommGroup G] (f : I → G), characterMonomial f 0 = 1

def characterMonomial_addStatement : Prop :=
  ∀ {I G : Type*} [CommGroup G] (f : I → G) (a b : CharacterExponent I),
    characterMonomial f (a + b) = characterMonomial f a * characterMonomial f b

def characterPrimeAngle_specStatement : Prop :=
  ∀ (w : CoreSpec.CompletePhase) (p : Nat.Primes),
    characterPrimeAngle w p ∈ Set.Ioc (-Real.pi) Real.pi ∧
      Circle.exp (characterPrimeAngle w p) = w p.val

def characterComparison_factorizationStatement : Prop :=
  ∀ (d : CharacterComparison) (f : ℕ → CoreSpec.CompletePhase) (j : ℕ),
    f j = comparisonPhase d j * d.limitPhase * residualPhase d f j

def zeroCharacterComparison_specStatement : Prop :=
  ∀ N : ℕ → ℕ+,
    IsCharacterComparisonAlong N (fun _ => 1) zeroCharacterComparison ∧
    (∀ j, comparisonPhase zeroCharacterComparison j = 1 ∧
      comparisonQuotient zeroCharacterComparison (fun _ => 1) j = 1 ∧
      residualPhase zeroCharacterComparison (fun _ => 1) j = 1) ∧
    HasCharacterCentreLimit N zeroCharacterComparison 1 ∧
    HasResidualMeanLimit N zeroCharacterComparison (fun _ => 1) 1 ∧
    (∀ z, structuredCharacterValue zeroCharacterComparison 1 z 1 = 1)

def measurableStructuredCharacterValueStatement : Prop :=
  ∀ (d : CharacterComparison) (c : Circle),
    Measurable (fun x : ResidueSpecs.profiniteIntValue × Circle =>
      structuredCharacterValue d c x.1 x.2)

abbrev CharacterExponentType := type_of% @CharacterExponent
abbrev characterMonomialType := type_of% @characterMonomial
abbrev ComparisonSucceedsType := type_of% @ComparisonSucceeds
abbrev StabilizedComparisonTestsType := type_of% @StabilizedComparisonTests
abbrev admissibleExponentsType := type_of% @admissibleExponents
abbrev CharacterComparisonType := type_of% @CharacterComparison
abbrev characterComparisonValue : CharacterComparisonType := CharacterComparison
abbrev comparisonPhaseType := type_of% @comparisonPhase
abbrev comparisonQuotientType := type_of% @comparisonQuotient
abbrev IsCharacterComparisonAlongType := type_of% @IsCharacterComparisonAlong
abbrev zeroCharacterComparisonType := type_of% @zeroCharacterComparison
abbrev IsCharacterComparisonFamilyType := type_of% @IsCharacterComparisonFamily
abbrev characterPrimeAngleType := type_of% @characterPrimeAngle
abbrev residualPhaseType := type_of% @residualPhase
abbrev characterCentreRotationType := type_of% @characterCentreRotation
abbrev HasCharacterCentreLimitType := type_of% @HasCharacterCentreLimit
abbrev residualMeanType := type_of% @residualMean
abbrev HasResidualMeanLimitType := type_of% @HasResidualMeanLimit
abbrev stripModulusType := type_of% @stripModulus
abbrev profiniteCharacterType := type_of% @profiniteCharacter
abbrev characterCentredSeriesType := type_of% @characterCentredSeries
abbrev structuredCharacterValueType := type_of% @structuredCharacterValue
abbrev structuredCharacterPathType := type_of% @structuredCharacterPath

end

end ArithmeticShiftLaws.CharacterDataSpec
