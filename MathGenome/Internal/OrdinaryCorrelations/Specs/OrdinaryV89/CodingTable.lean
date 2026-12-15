import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingTests
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Powerset

namespace OrdinaryV89.CodingTableSpec

open scoped BigOperators
open MeasureTheory

noncomputable section

def height (κ : ℝ) : ℕ := ⌈400 / κ⌉₊

def gamma (κ : ℝ) : ℝ := κ / 16

/-- Index `j : Fin (height κ)` represents level `j.val + 1` in the paper. -/
def exponentLower (N : ℕ) {κ : ℝ} (j : Fin (height κ)) : ℝ :=
  let L := Real.log N
  if j.val = 0 then L ^ 5 else (j.val + 1 : ℝ) * L ^ 3

def exponentUpper (N : ℕ) {κ : ℝ} (j : Fin (height κ)) : ℝ :=
  let L := Real.log N
  if j.val = 0 then 2 * L ^ 5 else (j.val + 1 + 1 / 2 : ℝ) * L ^ 3

/-- The integer points of the source's real half-open interval. -/
def exponentRange (N : ℕ) {κ : ℝ} (j : Fin (height κ)) : Finset ℕ :=
  Finset.Ico ⌈exponentLower N j⌉₊ ⌈exponentUpper N j⌉₊

abbrev Exponents (κ : ℝ) (N : ℕ) :=
  (j : Fin (height κ)) → ↥(exponentRange N j)

def primeBin (k : ℕ) : Finset Nat.Primes :=
  CodingTestsSpec.intervalPrimes (2 ^ k)

def subsetSize (κ : ℝ) (N k : ℕ) : ℕ :=
  ⌊(N : ℝ) ^ (-gamma κ) * ((primeBin k).card : ℝ)⌋₊

def subsetChoices (κ : ℝ) (N k : ℕ) : Finset (Finset Nat.Primes) :=
  (primeBin k).powersetCard (subsetSize κ N k)

abbrev Subsets {κ : ℝ} {N : ℕ} (k : Exponents κ N) :=
  (j : Fin (height κ)) → ↥(subsetChoices κ N (k j).val)

/-- A finite table records the exponent vector and a subset at each exponent. -/
abbrev Table (κ : ℝ) (N : ℕ) := Σ k : Exponents κ N, Subsets k

def A {κ : ℝ} {N : ℕ} (a : Table κ N) (j : Fin (height κ)) : Finset Nat.Primes :=
  (a.2 j).val

def prefixScale {κ : ℝ} {N : ℕ} (a : Table κ N) (j : Fin (height κ)) : ℕ :=
  2 ^ (∑ i : Fin (height κ) with i ≤ j, (a.1 i).val)

def scale {κ : ℝ} {N : ℕ} (a : Table κ N) : ℕ :=
  2 ^ (∑ i : Fin (height κ), (a.1 i).val)

def D {κ : ℝ} {N : ℕ} (a : Table κ N) (j : Fin (height κ)) : Finset Nat.Primes :=
  if j.val = 0 then A a j
  else if j.val + 1 = height κ then CodingTestsSpec.intervalPrimes (4 * scale a)
  else CodingTestsSpec.intervalPrimes (prefixScale a j)

/-- The exponent law is the product of the uniform laws on the ranges. -/
def exponentMass {κ : ℝ} {N : ℕ} (_ : Exponents κ N) : ℝ :=
  ∏ j : Fin (height κ), ((exponentRange N j).card : ℝ)⁻¹

/-- Given the entire exponent vector, the subset law is a product of uniform laws. -/
def subsetMass {κ : ℝ} {N : ℕ} (k : Exponents κ N) (_ : Subsets k) : ℝ :=
  ∏ j : Fin (height κ), ((subsetChoices κ N (k j).val).card : ℝ)⁻¹

def tableMass {κ : ℝ} {N : ℕ} (a : Table κ N) : ℝ :=
  exponentMass a.1 * subsetMass a.1 a.2

/-- Expectation over the finite table law, `E_tab`. -/
def tableAverage {κ : ℝ} {N : ℕ} (f : Table κ N → ℝ) : ℝ :=
  ∑ a, tableMass a * f a

abbrev Later {κ : ℝ} (j : Fin (height κ)) := {i : Fin (height κ) // j < i}

abbrev LevelDraw {κ : ℝ} {N : ℕ} (a : Table κ N) (j : Fin (height κ)) :=
  ↥(D a j) × ((i : Later j) → ↥(A a i.val))

def levelStep {κ : ℝ} {N : ℕ} {a : Table κ N} {j : Fin (height κ)}
    (x : LevelDraw a j) : ℕ :=
  x.1.val.val * ∏ i : Later j, (x.2 i).val.val

def levelMass {κ : ℝ} {N : ℕ} (a : Table κ N) (j : Fin (height κ))
    (_ : LevelDraw a j) : ℝ :=
  ((D a j).card : ℝ)⁻¹ * ∏ i : Later j, ((A a i.val).card : ℝ)⁻¹

/-- Average over the prime draws that generate a step. Coincident steps are counted
with their induced probability. -/
def stepAverage {κ : ℝ} {N : ℕ} (a : Table κ N) (j : Fin (height κ)) (f : ℕ → ℝ) : ℝ :=
  ∑ x : LevelDraw a j, levelMass a j x * f (levelStep x)

instance tableMeasurableSpace (κ : ℝ) (N : ℕ) : MeasurableSpace (Table κ N) := ⊤

/-- The long sampling law of Supplement §2. The table is drawn with its own law,
and the conditional law of the long sample is obtained at that table's scale. -/
def jointLaw {κ : ℝ} {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (M : ℝ → Measure Ω) (T : ℝ) : Measure (Table κ N × Ω) :=
  ∑ a : Table κ N,
    ENNReal.ofReal (tableMass a) • (M (scale a * T)).map (fun y => (a, y))

def memExponentRangeStatement : Prop :=
  ∀ (κ : ℝ) (N : ℕ) (j : Fin (height κ)) (k : ℕ),
    k ∈ exponentRange N j ↔ exponentLower N j ≤ k ∧ (k : ℝ) < exponentUpper N j

def exponentRangesEventuallyNonemptyStatement : Prop :=
  ∀ κ : ℝ, ∀ᶠ N : ℕ in Filter.atTop, ∀ j : Fin (height κ), (exponentRange N j).Nonempty

def subsetChoicesNonemptyStatement : Prop :=
  ∀ (κ : ℝ) (N k : ℕ), 0 < κ → 1 ≤ N → (subsetChoices κ N k).Nonempty

def subsetSpecificationStatement : Prop :=
  ∀ (κ : ℝ) (N : ℕ) (a : Table κ N) (j : Fin (height κ)),
    A a j ⊆ primeBin (a.1 j).val ∧ (A a j).card = subsetSize κ N (a.1 j).val

def scaleAtLastStatement : Prop :=
  ∀ (κ : ℝ) (N : ℕ) (a : Table κ N) (j : Fin (height κ)),
    j.val + 1 = height κ → prefixScale a j = scale a

def tableMassNonnegativeStatement : Prop :=
  ∀ (κ : ℝ) (N : ℕ) (a : Table κ N), 0 ≤ tableMass a

def exponentLawNormalizedStatement : Prop :=
  ∀ (κ : ℝ) (N : ℕ), (∀ j : Fin (height κ), (exponentRange N j).Nonempty) →
    ∑ k : Exponents κ N, exponentMass k = 1

def subsetLawNormalizedStatement : Prop :=
  ∀ (κ : ℝ) (N : ℕ) (k : Exponents κ N), 0 < κ → 1 ≤ N →
    ∑ v : Subsets k, subsetMass k v = 1

def tableLawEventuallyNormalizedStatement : Prop :=
  ∀ κ : ℝ, 0 < κ → κ < 1 →
    ∀ᶠ N : ℕ in Filter.atTop, ∑ a : Table κ N, tableMass a = 1

def levelMassNonnegativeStatement : Prop :=
  ∀ (κ : ℝ) (N : ℕ) (a : Table κ N) (j : Fin (height κ)) (x : LevelDraw a j),
    0 ≤ levelMass a j x

def levelLawNormalizedStatement : Prop :=
  ∀ (κ : ℝ) (N : ℕ) (a : Table κ N) (j : Fin (height κ)),
    (D a j).Nonempty → (∀ i : Later j, (A a i.val).Nonempty) →
    ∑ x : LevelDraw a j, levelMass a j x = 1

def jointLawSliceStatement : Prop :=
  ∀ (κ : ℝ) (N : ℕ) {Ω : Type*} [MeasurableSpace Ω]
    (M : ℝ → Measure Ω) (T : ℝ) (a : Table κ N) (s : Set Ω), MeasurableSet s →
    jointLaw M T ({a} ×ˢ s) = ENNReal.ofReal (tableMass a) * M (scale a * T) s

def jointLawNormalizedStatement : Prop :=
  ∀ (κ : ℝ) (N : ℕ) {Ω : Type*} [MeasurableSpace Ω]
    (M : ℝ → Measure Ω) (T : ℝ),
    (∑ a : Table κ N, tableMass a = 1) →
    (∀ a : Table κ N, M (scale a * T) Set.univ = 1) →
    jointLaw (κ := κ) (N := N) M T Set.univ = 1

def heightType := type_of% @height
def gammaType := type_of% @gamma
def exponentLowerType := type_of% @exponentLower
def exponentUpperType := type_of% @exponentUpper
def exponentRangeType := type_of% @exponentRange
def ExponentsType := type_of% @Exponents
def primeBinType := type_of% @primeBin
def subsetSizeType := type_of% @subsetSize
def subsetChoicesType := type_of% @subsetChoices
def SubsetsType := type_of% @Subsets
def TableType := type_of% @Table
def AType := type_of% @A
def prefixScaleType := type_of% @prefixScale
def scaleType := type_of% @scale
def DType := type_of% @D
def exponentMassType := type_of% @exponentMass
def subsetMassType := type_of% @subsetMass
def tableMassType := type_of% @tableMass
def tableAverageType := type_of% @tableAverage
def LaterType := type_of% @Later
def LevelDrawType := type_of% @LevelDraw
def levelStepType := type_of% @levelStep
def levelMassType := type_of% @levelMass
def stepAverageType := type_of% @stepAverage
def tableMeasurableSpaceType := type_of% @tableMeasurableSpace
def jointLawType := type_of% @jointLaw

end

end OrdinaryV89.CodingTableSpec
