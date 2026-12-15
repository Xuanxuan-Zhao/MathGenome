import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticIdeals
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace OrdinaryV89.SexticSieveDefs.Spec

open LocalUniformity.Eisenstein
open scoped BigOperators

noncomputable section

abbrev sixthPowerFreeType := NonzeroIdeal → Prop

def sixthPowerFreeValue (b : NonzeroIdeal) : Prop :=
  ∀ P : Ideal Integer, idealValuation P b < 6

abbrev columnsType := Set (Ideal Integer) → ℝ → Set NonzeroIdeal

/-- Both the rows and the columns of the restricted sieve use this cutoff. -/
def columnsValue (S : Set (Ideal Integer)) (B : ℝ) : Set NonzeroIdeal :=
  {b | IsGood S b.val ∧ sixthPowerFreeValue b ∧ (idealNorm b : ℝ) ≤ B}

def columnsFinite : Prop :=
  ∀ (S : Set (Ideal Integer)) (B : ℝ), (columnsValue S B).Finite

abbrev componentType := NonzeroIdeal → Fin 5 → Ideal Integer

/-- The squarefree component of exponent `j`, for `j = 1, …, 5`. -/
def componentValue (b : NonzeroIdeal) (j : Fin 5) : Ideal Integer :=
  ∏ᶠ P ∈ {P : Ideal Integer | idealValuation P b = j.val + 1}, P

abbrev radicalType := NonzeroIdeal → Ideal Integer

/-- The product of the five components on sixth-power-free ideals. -/
def radicalValue (b : NonzeroIdeal) : Ideal Integer :=
  idealRadical b

def radicalComponents : Prop :=
  ∀ b : NonzeroIdeal, sixthPowerFreeValue b → radicalValue b = ∏ j : Fin 5, componentValue b j

abbrev matrixType := (S : Set (Ideal Integer)) → (A B : ℝ) → Matrix (columnsValue S A) (columnsValue S B) ℂ

def matrixValue (S : Set (Ideal Integer)) (A B : ℝ) :
    Matrix (columnsValue S A) (columnsValue S B) ℂ :=
  fun m b => sexticSymbol b.val (normalizedGenerator m.val)

abbrev sieveNormType := Set (Ideal Integer) → ℝ → ℝ → ℝ

/-- The square of the operator norm between the two finite Euclidean spaces. -/
def sieveNormValue (S : Set (Ideal Integer)) (A B : ℝ) : ℝ := by
  classical
  exact if h : Finite (columnsValue S A) ∧ Finite (columnsValue S B) then
    letI : Finite (columnsValue S A) := h.1
    letI : Finite (columnsValue S B) := h.2
    letI := Fintype.ofFinite (columnsValue S A)
    letI := Fintype.ofFinite (columnsValue S B)
    ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (matrixValue S A B))‖ ^ 2
  else 0

def sieveNormEmpty : Prop :=
  ∀ (S : Set (Ideal Integer)) (A B : ℝ),
    (IsEmpty (columnsValue S A) ∨ IsEmpty (columnsValue S B)) → sieveNormValue S A B = 0

abbrev hypothesisType := Set (Ideal Integer) → ℝ → Prop

/-- The constant in the loss is uniform in the two cutoffs for fixed `S` and `β`. -/
def hypothesisValue (S : Set (Ideal Integer)) (β : ℝ) : Prop :=
  SexticIdeals.Spec.sieveBoundValue (ι := ℝ × ℝ) Prod.fst Prod.snd
    (fun p => sieveNormValue S p.1 p.2)
    (fun p => p.1 + p.2 ^ β + p.1 ^ (5 / 6 : ℝ) * p.2 ^ (1 / 3 : ℝ) +
      p.1 ^ (1 / 3 : ℝ) * p.2 ^ (5 / 6 : ℝ))

abbrev dualBoundType := ℝ → ℝ → ℝ → ℝ

def dualBoundValue (β Z X : ℝ) : ℝ :=
  X * Z ^ (1 / 6 : ℝ) + Z ^ β + Z ^ (5 / 6 : ℝ) * X ^ (1 / 3 : ℝ) +
    Z ^ (1 / 3 : ℝ) * X ^ (5 / 6 : ℝ)

abbrev commonRadicalType := NonzeroIdeal → NonzeroIdeal → Ideal Integer

/-- The gcd of the radicals, with ideal divisibility ordered by reverse inclusion. -/
def commonRadicalValue (b b' : NonzeroIdeal) : Ideal Integer :=
  radicalValue b ⊔ radicalValue b'

abbrev matchingRadicalType := NonzeroIdeal → NonzeroIdeal → Ideal Integer

def matchingRadicalValue (b b' : NonzeroIdeal) : Ideal Integer :=
  ∏ᶠ P ∈ {P : Ideal Integer |
    0 < idealValuation P b ∧ idealValuation P b = idealValuation P b'}, P

abbrev differingRadicalType := NonzeroIdeal → NonzeroIdeal → Ideal Integer

def differingRadicalValue (b b' : NonzeroIdeal) : Ideal Integer :=
  ∏ᶠ P ∈ {P : Ideal Integer |
    0 < idealValuation P b ∧ 0 < idealValuation P b' ∧
      idealValuation P b ≠ idealValuation P b'}, P

abbrev radicalOutsideType := NonzeroIdeal → Ideal Integer → Ideal Integer

/-- The part of the radical of `b` supported away from the divisors of `g`. -/
def radicalOutsideValue (b : NonzeroIdeal) (g : Ideal Integer) : Ideal Integer :=
  ∏ᶠ P ∈ {P : Ideal Integer | 0 < idealValuation P b ∧ ¬g ≤ P}, P

abbrev conductorType := NonzeroIdeal → NonzeroIdeal → Ideal Integer

def conductorValue (b b' : NonzeroIdeal) : Ideal Integer :=
  differingRadicalValue b b' * radicalOutsideValue b (commonRadicalValue b b') *
    radicalOutsideValue b' (commonRadicalValue b b')

abbrev conductorNormType := NonzeroIdeal → NonzeroIdeal → ℕ

def conductorNormValue (b b' : NonzeroIdeal) : ℕ :=
  Nat.card (Integer ⧸ conductorValue b b')

abbrev sharedPartType := NonzeroIdeal → Ideal Integer → Ideal Integer

/-- The full prime powers of `b` at the primes dividing `g`. -/
def sharedPartValue (b : NonzeroIdeal) (g : Ideal Integer) : Ideal Integer :=
  ∏ᶠ P ∈ {P : Ideal Integer | g ≤ P}, P ^ idealValuation P b

abbrev linearPartType := NonzeroIdeal → Ideal Integer → Ideal Integer

/-- The part of `b` of exponent one away from `g`. -/
def linearPartValue (b : NonzeroIdeal) (g : Ideal Integer) : Ideal Integer :=
  ∏ᶠ P ∈ {P : Ideal Integer | idealValuation P b = 1 ∧ ¬g ≤ P}, P

abbrev higherPartType := NonzeroIdeal → Ideal Integer → Ideal Integer

/-- The full prime powers of `b` of exponent at least two away from `g`. -/
def higherPartValue (b : NonzeroIdeal) (g : Ideal Integer) : Ideal Integer :=
  ∏ᶠ P ∈ {P : Ideal Integer | 2 ≤ idealValuation P b ∧ ¬g ≤ P}, P ^ idealValuation P b

abbrev inBlockType := (Fin 5 → ℕ) → NonzeroIdeal → Prop

/-- The dyadic block with lower endpoints `2 ^ k j` in the component norms. -/
def inBlockValue (k : Fin 5 → ℕ) (b : NonzeroIdeal) : Prop :=
  ∀ j : Fin 5, InDyadicBand ((2 : ℝ) ^ k j) (Nat.card (Integer ⧸ componentValue b j) : ℝ)

abbrev blockScaleType := (Fin 5 → ℕ) → ℝ

def blockScaleValue (k : Fin 5 → ℕ) : ℝ :=
  ∏ j : Fin 5, (2 : ℝ) ^ k j

abbrev reducedScaleType := ℝ → NonzeroIdeal → NonzeroIdeal → ℝ

/-- The scale `U'` obtained by dividing the radical scale `U` by `q_g`. -/
def reducedScaleValue (U : ℝ) (b b' : NonzeroIdeal) : ℝ :=
  U / (Nat.card (Integer ⧸ commonRadicalValue b b') : ℝ)

abbrev dualScaleType := ℝ → ℝ → NonzeroIdeal → NonzeroIdeal → NonzeroIdeal → ℝ

/-- The dual length `Z` for a divisor `e` of the matching part. -/
def dualScaleValue (A U : ℝ) (b b' : NonzeroIdeal) (e : NonzeroIdeal) : ℝ :=
  reducedScaleValue U b b' ^ 2 * (Nat.card (Integer ⧸ differingRadicalValue b b') : ℝ) *
    (idealNorm e : ℝ) / A

abbrev coefficientMassType := (family : Set NonzeroIdeal) → (family → ℂ) →
  Ideal Integer → Ideal Integer → Ideal Integer → Ideal Integer → ℝ

/-- Squared coefficient mass within a column family, with shared part `d`,
higher part `y` and a divisor `t` of the linear part. -/
def coefficientMassValue (family : Set NonzeroIdeal) (z : family → ℂ)
    (g d y t : Ideal Integer) : ℝ := by
  classical
  exact ∑ᶠ b : family,
    if sharedPartValue b.val g = d ∧ higherPartValue b.val g = y ∧ linearPartValue b.val g ≤ t
    then ‖z b‖ ^ 2 else 0

end

end OrdinaryV89.SexticSieveDefs.Spec
