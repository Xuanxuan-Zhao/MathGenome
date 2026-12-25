import Mathlib.Data.Matrix.Mul
import Mathlib.RingTheory.Ideal.Quotient.Operations
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_GroebnerDefs
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_PolynomialDefs

/-! The FGLM state, single-candidate transitions, and arithmetic charges. -/

namespace JointGeometry.FGLM

open scoped BigOperators

universe u v

abbrev Monomial (n : ℕ) := Fin n →₀ ℕ
abbrev Column (K : Type u) (D : ℕ) := Fin D → K

/-- Input coordinates refer to the old basis. The order is the new order. -/
structure Input (K : Type u) (n D : ℕ) where
  order : MonomialOrder.{0, v} (Fin n)
  unit : Column K D
  multiplication : Fin n → Matrix (Fin D) (Fin D) K

/-- Computability is on the finite exponent representation. -/
structure OrderComparison {n : ℕ} (order : MonomialOrder.{0, v} (Fin n)) where
  less : Exponent n → Exponent n → Bool
  computable : Computable₂ less
  correct : ∀ a b,
    less a b = true ↔ order.toSyn (Exponent.toFinsupp a) < order.toSyn (Exponent.toFinsupp b)

structure Accepted (K : Type u) (n D : ℕ) where
  monomial : Monomial n
  coordinates : Column K D

/-- Store the coefficients of the dependence, with their corresponding monomials. -/
structure Relation (K : Type u) (n : ℕ) where
  head : Monomial n
  tail : List (Monomial n × K)

structure State (K : Type u) (n D : ℕ) where
  frontier : List (Monomial n)
  accepted : List (Accepted K n D)
  relations : List (Relation K n)

/-- Which quotient vector to read or compute for an unpruned candidate. -/
inductive VectorSource (n r : ℕ) where
  | unit
  | multiple (variableIndex : Fin n) (parent : Fin r)

inductive TestOutcome (K : Type u) (n r : ℕ) where
  | skip
  | dependent (source : VectorSource n r) (coefficients : Fin r → K)
  | independent (source : VectorSource n r)

end JointGeometry.FGLM

namespace Specs.GEO02.FGLMDefs

set_option linter.checkUnivs false

open JointGeometry.FGLM
open scoped BigOperators

universe u v

variable {K : Type u} {n D : ℕ}

abbrev inputValue := Input.{u, v}
abbrev orderComparisonValue := @OrderComparison.{v}
abbrev acceptedValue := Accepted.{u}
abbrev relationValue := Relation.{u}
abbrev stateValue := State.{u}
abbrev vectorSourceValue := VectorSource
abbrev testOutcomeValue := TestOutcome.{u}

def initialValue (K : Type u) (n D : ℕ) : State K n D :=
  ⟨[0], [], []⟩

/-- The coordinate map can be the coordinate map of the old standard monomial basis.
The transition only needs its compatibility with the supplied unit and multiplication. -/
def representsQuotientValue [Field K] (input : Input.{u, v} K n D)
    (I : Ideal (MvPolynomial (Fin n) K))
    (coordinates : (MvPolynomial (Fin n) K ⧸ I) ≃ₗ[K] Column K D) : Prop :=
  input.unit = coordinates 1 ∧
    ∀ i q, (input.multiplication i).mulVec (coordinates q) =
      coordinates (Ideal.Quotient.mk I (MvPolynomial.X i) * q)

noncomputable def polynomialValue [Field K] (relation : Relation K n) :
    MvPolynomial (Fin n) K :=
  MvPolynomial.monomial relation.head 1 -
    (relation.tail.map fun (a, c) => MvPolynomial.monomial a c).sum

noncomputable def variableMultipleValue (a : Monomial n) (i : Fin n) : Monomial n :=
  a + Finsupp.single i 1

def leastFirstValue (order : MonomialOrder.{0, v} (Fin n)) (frontier : List (Monomial n)) :
    Prop :=
  frontier.Pairwise fun a b => order.toSyn a < order.toSyn b

/-- This specifies insertion of every variable multiple, with duplicate suppression.
Strict sorting ensures there is at most one copy of each monomial in the new list. -/
def enqueuesMultiplesValue (order : MonomialOrder.{0, v} (Fin n)) (a : Monomial n)
    (pending frontier : List (Monomial n)) : Prop :=
  leastFirstValue order frontier ∧
    ∀ b, b ∈ frontier ↔ b ∈ pending ∨ ∃ i, variableMultipleValue a i = b

noncomputable def sourceMonomialValue (accepted : List (Accepted K n D))
    (source : VectorSource n accepted.length) : Monomial n :=
  match source with
  | .unit => 0
  | .multiple i parent => variableMultipleValue (accepted.get parent).monomial i

def sourceColumnValue [Field K] (input : Input.{u, v} K n D)
    (accepted : List (Accepted K n D)) (source : VectorSource n accepted.length) : Column K D :=
  match source with
  | .unit => input.unit
  | .multiple i parent => (input.multiplication i).mulVec (accepted.get parent).coordinates

def linearCombinationValue [Field K] (accepted : List (Accepted K n D))
    (coefficients : Fin accepted.length → K) : Column K D :=
  ∑ j : Fin accepted.length, coefficients j • (accepted.get j).coordinates

def dependenceRelationValue (a : Monomial n) (accepted : List (Accepted K n D))
    (coefficients : Fin accepted.length → K) : Relation K n :=
  ⟨a, List.ofFn fun j => ((accepted.get j).monomial, coefficients j)⟩

/-- Pop the least pending monomial. Divisibility uses the componentwise exponent order. -/
def stepValue [Field K] (input : Input.{u, v} K n D) (before : State K n D)
    (outcome : TestOutcome K n before.accepted.length) (after : State K n D) : Prop :=
  leastFirstValue input.order before.frontier ∧
    ∃ a pending, before.frontier = a :: pending ∧
      let pruned := ∃ g ∈ before.relations, g.head ≤ a
      match outcome with
      | .skip =>
          pruned ∧ after = ⟨pending, before.accepted, before.relations⟩
      | .dependent source coefficients =>
          ¬ pruned ∧ sourceMonomialValue before.accepted source = a ∧
            sourceColumnValue input before.accepted source =
              linearCombinationValue before.accepted coefficients ∧
            after = ⟨pending, before.accepted,
              before.relations ++ [dependenceRelationValue a before.accepted coefficients]⟩
      | .independent source =>
          ¬ pruned ∧ sourceMonomialValue before.accepted source = a ∧
            let vector := sourceColumnValue input before.accepted source
            (∀ coefficients, vector ≠ linearCombinationValue before.accepted coefficients) ∧
              enqueuesMultiplesValue input.order a pending after.frontier ∧
              after.accepted = before.accepted ++ [⟨a, vector⟩] ∧
              after.relations = before.relations

/-- Arithmetic for a dense matrix–vector product with each dot product accumulated
from zero: one multiplication and one addition for each of the D² entries. -/
def sourceFieldOperationsValue {r : ℕ} (D : ℕ) : VectorSource n r → ℕ
  | .unit => 0
  | .multiple _ _ => 2 * D * D

/-- Combine the quotient-vector charge with the field-operation count of the one
incremental echelon update (including recovery of dependence coefficients). The
caller supplies that update's measured count. Equality checks and queue work do not
contribute field operations. -/
def testFieldOperationsValue {r : ℕ} (D : ℕ) (outcome : TestOutcome K n r)
    (incrementalFieldOperations : ℕ) : ℕ :=
  match outcome with
  | .skip => 0
  | .dependent source _ | .independent source =>
      sourceFieldOperationsValue D source + incrementalFieldOperations

def inputType :=
  Type u → ℕ → ℕ → Type (max u (v + 1))

def orderComparisonType :=
  ∀ {n : ℕ}, MonomialOrder.{0, v} (Fin n) → Type

def acceptedType :=
  Type u → ℕ → ℕ → Type u

def relationType :=
  Type u → ℕ → Type u

def stateType :=
  Type u → ℕ → ℕ → Type u

def vectorSourceType :=
  ℕ → ℕ → Type

def testOutcomeType :=
  Type u → ℕ → ℕ → Type u

def initialType :=
  ∀ (K : Type u) (n D : ℕ), State K n D

def representsQuotientType :=
  ∀ {K : Type u} {n D : ℕ} [Field K],
    Input.{u, v} K n D → (I : Ideal (MvPolynomial (Fin n) K)) →
    ((MvPolynomial (Fin n) K ⧸ I) ≃ₗ[K] Column K D) → Prop

def polynomialType :=
  ∀ {K : Type u} {n : ℕ} [Field K], Relation K n → MvPolynomial (Fin n) K

def variableMultipleType :=
  ∀ {n : ℕ}, Monomial n → Fin n → Monomial n

def leastFirstType :=
  ∀ {n : ℕ}, MonomialOrder.{0, v} (Fin n) → List (Monomial n) → Prop

def enqueuesMultiplesType :=
  ∀ {n : ℕ}, MonomialOrder.{0, v} (Fin n) →
    Monomial n → List (Monomial n) → List (Monomial n) → Prop

def sourceMonomialType :=
  ∀ {K : Type u} {n D : ℕ} (accepted : List (Accepted K n D)),
    VectorSource n accepted.length → Monomial n

def sourceColumnType :=
  ∀ {K : Type u} {n D : ℕ} [Field K], Input.{u, v} K n D →
    (accepted : List (Accepted K n D)) → VectorSource n accepted.length → Column K D

def linearCombinationType :=
  ∀ {K : Type u} {n D : ℕ} [Field K] (accepted : List (Accepted K n D)),
    (Fin accepted.length → K) → Column K D

def dependenceRelationType :=
  ∀ {K : Type u} {n D : ℕ}, Monomial n → (accepted : List (Accepted K n D)) →
    (Fin accepted.length → K) → Relation K n

def stepType :=
  ∀ {K : Type u} {n D : ℕ} [Field K], Input.{u, v} K n D → (before : State K n D) →
    TestOutcome K n before.accepted.length → State K n D → Prop

def sourceFieldOperationsType :=
  ∀ {n r : ℕ}, ℕ → VectorSource n r → ℕ

def testFieldOperationsType :=
  ∀ {K : Type u} {n r : ℕ}, ℕ → TestOutcome K n r → ℕ → ℕ

end Specs.GEO02.FGLMDefs
