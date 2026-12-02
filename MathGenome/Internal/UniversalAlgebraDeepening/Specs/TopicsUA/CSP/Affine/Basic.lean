import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.LinearAlgebra.Dimension.Finrank
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Instances.Walks

/-! Prime-field coordinate data for the affine part of the CSP algorithm. -/

namespace TopicsUA.CSP.Affine

open UniversalAlgebra
open scoped BigOperators

universe u v

/-- Finite prime blocks, with a coordinate count for each distinct prime. -/
structure PrimeSpace where
  primes : Finset ℕ
  isPrime : ∀ p ∈ primes, Nat.Prime p
  dimension : primes → ℕ

namespace PrimeSpace

variable (P : PrimeSpace)

/-- A scalar field indexed by a prime of the presentation. -/
abbrev Scalar (p : P.primes) := ZMod p.val

instance primeFact (p : P.primes) : Fact (Nat.Prime p.val) :=
  ⟨P.isPrime p.val p.property⟩

instance scalarNeZero (p : P.primes) : NeZero p.val :=
  ⟨(P.isPrime p.val p.property).ne_zero⟩

/-- The vector space at one prime. -/
abbrev Block (p : P.primes) := Fin (P.dimension p) → P.Scalar p

/-- The product of the primewise vector spaces. -/
abbrev Point := ∀ p : P.primes, P.Block p

/-- The individual scalar coordinates, including their prime labels. -/
abbrev Coordinate := Σ p : P.primes, Fin (P.dimension p)

instance : Fintype P.Point := Pi.instFintype

end PrimeSpace

namespace BasicSpec

def validArity (P : PrimeSpace) (m : ℕ) : Prop :=
  3 ≤ m ∧ ∀ p : P.primes, P.dimension p ≠ 0 → p.val ∣ m - 1

def sumInputs (P : PrimeSpace) {m : ℕ} (a : Fin m → P.Point) : P.Point :=
  fun p i => ∑ j, a j p i

end BasicSpec

/-- A prime-space presentation for the common designated operation of arity `m`.
A block of dimension zero contributes no scalar coordinates. -/
structure PrimeLinearSpace (m : ℕ) extends PrimeSpace where
  validArity : BasicSpec.validArity toPrimeSpace m

namespace PrimeLinearSpace

abbrev Point {m : ℕ} (P : PrimeLinearSpace m) := P.toPrimeSpace.Point

/-- Interpret the common one-operation signature by coordinatewise summation. -/
def algebraSpec {m : ℕ} (P : PrimeLinearSpace m) :
    Algebra (OperationIdentitiesSpec.signature m) P.Point :=
  OperationIdentitiesSpec.algebra (BasicSpec.sumInputs P.toPrimeSpace)

end PrimeLinearSpace

/-- An affine subset is represented by a translate of a subspace in each prime block. -/
structure AffineSubset (P : PrimeSpace) where
  base : P.Point
  direction : ∀ p : P.primes, Submodule (P.Scalar p) (P.Block p)

/-- A nonconstant equation uses a single prime. Over that field, a nonzero
functional to the field has rank one. The constant equations allow full and empty sets. -/
inductive Equation (P : PrimeSpace) where
  | linear (p : P.primes) (f : P.Block p →ₗ[P.Scalar p] P.Scalar p)
      (nonzero : f ≠ 0) (rhs : P.Scalar p)
  | identity
  | contradiction

/-- A congruence quotient together with its coordinates as a prime-linear algebra. -/
structure LinearQuotient {m : ℕ} {D : Type u}
    (A : Algebra (OperationIdentitiesSpec.signature m) D) where
  congruence : Congruence A
  space : PrimeLinearSpace m
  coordinateIso : AlgIso congruence.quotientAlgebra space.algebraSpec

namespace BasicSpec

def quotientMap {m : ℕ} {D : Type u}
    {A : Algebra (OperationIdentitiesSpec.signature m) D} (Q : LinearQuotient A) :
    Hom A Q.space.algebraSpec :=
  Q.coordinateIso.toHom.comp Q.congruence.quotientMap

end BasicSpec

/-- A parameter product and its compatible map into the product of chosen domain quotients.
The choice of quotient can later be specialized to the least linear quotient. -/
structure ParameterFamily {m : ℕ} {V : Type v} {D : V → Type u}
    (A : ∀ x, Algebra (OperationIdentitiesSpec.signature m) (D x)) where
  space : PrimeLinearSpace m
  quotients : ∀ x, LinearQuotient (A x)
  parametrization : Hom space.algebraSpec (Algebra.pi fun x => (quotients x).space.algebraSpec)

namespace BasicSpec

def unit (P : PrimeSpace) (c : P.Coordinate) : P.Point :=
  Pi.single c.1 (Pi.single c.2 1)

def isPrimeLinear {m : ℕ} {D : Type u}
    (A : Algebra (OperationIdentitiesSpec.signature m) D) : Prop :=
  ∃ P : PrimeLinearSpace m, Nonempty (AlgIso A P.algebraSpec)

def affinePoints {P : PrimeSpace} (E : AffineSubset P) : Set P.Point :=
  {a | ∀ p : P.primes, a p - E.base p ∈ E.direction p}

noncomputable def codimension {P : PrimeSpace} (E : AffineSubset P) : ℕ :=
  ∑ p : P.primes, (P.dimension p - Module.finrank (P.Scalar p) (E.direction p))

def isAffine {P : PrimeSpace} (R : Set P.Point) : Prop :=
  ∃ E : AffineSubset P, affinePoints E = R

def isAffineOfCodimension {P : PrimeSpace} (R : Set P.Point) (d : ℕ) : Prop :=
  ∃ E : AffineSubset P, affinePoints E = R ∧ codimension E = d

def equationPoints {P : PrimeSpace} (e : Equation P) : Set P.Point :=
  match e with
  | .linear p f _ b => {a | f (a p) = b}
  | .identity => Set.univ
  | .contradiction => ∅

section Lifting

variable {m : ℕ} {V : Type v} {D : V → Type u}
  {A : ∀ x, Algebra (OperationIdentitiesSpec.signature m) (D x)}

/-- The parameters realized by actual solutions with the prescribed quotient values. -/
def liftingSet (F : ParameterFamily A) (I : TableInstance D) : Set F.space.Point :=
  {b | ∃ a ∈ I.solutionsSpec, ∀ x, quotientMap (F.quotients x) (a x) = F.parametrization b x}

/-- The parameters realized when the selected occurrence is enlarged and its new
field coordinate is held to the prescribed value. All other occurrences still hold. -/
def liftingSetAt (F : ParameterFamily A) (I : TableInstance D) (k : I.Index)
    {p : ℕ} (R : Set (ScopeTuple D (I.table k).scope × ZMod p)) (value : ZMod p) :
    Set F.space.Point :=
  {b | ∃ a : I.Assignment,
    (∀ j : I.Index, j ≠ k → (I.table j).holdsSpec a) ∧
    ((fun i : (I.table k).scope => a i.val), value) ∈ R ∧
    ∀ x, quotientMap (F.quotients x) (a x) = F.parametrization b x}

/-- All parameter and field-value pairs realized by the enlarged instance. -/
def liftingRelation (F : ParameterFamily A) (I : TableInstance D) (k : I.Index)
    {p : ℕ} (R : Set (ScopeTuple D (I.table k).scope × ZMod p)) :
    Set (F.space.Point × ZMod p) :=
  {bc | bc.1 ∈ liftingSetAt F I k R bc.2}

/-- Properness in the parameter space, with full lifting restored by each single
simultaneous replacement. An empty lifting set is permitted. -/
def minimallyDeficient [∀ x, Finite (D x)] (F : ParameterFamily A) (I : TableInstance D) : Prop :=
  liftingSet F I ≠ Set.univ ∧
    ∀ k : I.Index, liftingSet F (I.replaceByWeakeningsSpec A k) = Set.univ

end Lifting

private def typeOf {T : Sort _} (_ : T) := T

def ValidArityType := typeOf validArity
def SumInputsType := typeOf @sumInputs
def AlgebraType := typeOf @PrimeLinearSpace.algebraSpec
def UnitType := typeOf unit
def IsPrimeLinearType := typeOf @isPrimeLinear
def AffinePointsType := typeOf @affinePoints
def CodimensionType := typeOf @codimension
def IsAffineType := typeOf @isAffine
def IsAffineOfCodimensionType := typeOf @isAffineOfCodimension
def EquationPointsType := typeOf @equationPoints
def QuotientMapType := typeOf @quotientMap
def LiftingSetType := typeOf @liftingSet
def LiftingSetAtType := typeOf @liftingSetAt
def LiftingRelationType := typeOf @liftingRelation
def MinimallyDeficientType := typeOf @minimallyDeficient

def unitAtCoordinate : Prop :=
  ∀ (P : PrimeSpace) (c : P.Coordinate), unit P c c.1 c.2 = 1

def unitOffPrime : Prop :=
  ∀ (P : PrimeSpace) (c : P.Coordinate) (p : P.primes), p ≠ c.1 → unit P c p = 0

def unitOffCoordinate : Prop :=
  ∀ (P : PrimeSpace) (c : P.Coordinate) (i : Fin (P.dimension c.1)),
    i ≠ c.2 → unit P c c.1 i = 0

def subsingletonPointIff : Prop :=
  ∀ P : PrimeSpace, Subsingleton P.Point ↔ ∀ p : P.primes, P.dimension p = 0

def sumIsSpecialWNU : Prop :=
  ∀ {m : ℕ} (P : PrimeLinearSpace m),
    OperationIdentitiesSpec.specialWNU (sumInputs (m := m) P.toPrimeSpace)

def quotientMapSurjective : Prop :=
  ∀ {m : ℕ} {D : Type u} {A : Algebra (OperationIdentitiesSpec.signature m) D}
    (Q : LinearQuotient A), Function.Surjective (quotientMap Q)

def quotientMapEqIff : Prop :=
  ∀ {m : ℕ} {D : Type u} {A : Algebra (OperationIdentitiesSpec.signature m) D}
    (Q : LinearQuotient A) (a b : D), quotientMap Q a = quotientMap Q b ↔ Q.congruence a b

def memLiftingSetIffFiberSolvable : Prop :=
  ∀ {m : ℕ} {V : Type v} {D : V → Type u}
    {A : ∀ x, Algebra (OperationIdentitiesSpec.signature m) (D x)}
    (F : ParameterFamily A) (I : TableInstance D) (b : F.space.Point),
    b ∈ liftingSet F I ↔
      (I.capSpec fun x => {a | quotientMap (F.quotients x) a = F.parametrization b x}).SolvableSpec

end BasicSpec

end TopicsUA.CSP.Affine
