import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.TimeModel
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.AffineLiftingQueries

/-! The unary bit interface for scoped quotient arithmetic (tags 6–9). -/

namespace TopicsUA.CSP.Runtime.ScopedFieldWordsSpec

open Affine Affine.BasicSpec Affine.LiftingQueriesSpec UniversalAlgebra

universe u v

abbrev Word := TimeModelSpec.Word

/-- Local quotient rows use the sorted selected coordinates of the ambient space. -/
structure ScopeRows (P : PrimeSpace) where
  selected : Finset P.Coordinate
  rows : List (projectionSpace P selected).Point

def initialEquations {P : PrimeSpace} (tables : List (ScopeRows P)) : List (Equation P) :=
  tables.flatMap fun T => (finiteRowEquations T.rows.toFinset).map (extendEquation T.selected)

/-- Each value is represented by its own quotient scalars in the global grouping.
Only the coordinates assigned to the variable are tested. -/
def masks {P : PrimeSpace} {n : Nat} (owner : P.Coordinate → Fin n)
    (values : Fin n → List P.Point) (s : Finset P.Coordinate)
    (x : (projectionSpace P s).Point) : Fin n → List Bool :=
  fun v => (values v).map fun a => decide (∀ p (i : Fin ((projectionSpace P s).dimension p)),
    owner ⟨p, (selectIndex P s p i).val⟩ = v →
      a p (selectIndex P s p i).val = x p i)

def encodeList {α : Type*} (encode : α → Word) (xs : List α) : Word :=
  TimeModelSpec.unary xs.length ++ xs.flatMap encode

def encodeVector {P : PrimeSpace} {n : P.primes → Nat} (x : (∀ p : P.primes, Fin (n p) → P.Scalar p)) : Word :=
  (Finset.univ : Finset P.primes).sort.flatMap fun p =>
    (List.finRange (n p)).flatMap fun i => TimeModelSpec.unary (x p i).val

def encodeSpace (P : PrimeSpace) : Word :=
  encodeList (fun p : P.primes => TimeModelSpec.unary p.val ++ TimeModelSpec.unary (P.dimension p))
    (Finset.univ : Finset P.primes).sort

def encodeSelected (P : PrimeSpace) (s : Finset P.Coordinate) : Word :=
  (MembershipQuerySpec.coordinates P).map fun c => decide (c ∈ s)

def encodeEquation {P : PrimeSpace} : Equation P → Word
  | .identity => [false, false]
  | .contradiction => [false, true]
  | .linear p f _ rhs =>
    true :: (TimeModelSpec.unary p.val ++ TimeModelSpec.unary rhs.val ++
      (List.finRange (P.dimension p)).flatMap fun i => TimeModelSpec.unary (f (Pi.single i 1)).val)

/-- A successful record is prefixed by true. The empty result represents a
malformed record. Full fiber queries select every coordinate. -/
inductive Request
  | scopeRows (P : PrimeSpace) (tables : List (ScopeRows P))
  | select (P : PrimeSpace) (s : Finset P.Coordinate) (x : P.Point)
  | masks (P : PrimeSpace) (n : Nat) (owner : P.Coordinate → Fin n)
      (values : Fin n → List P.Point) (s : Finset P.Coordinate)
      (x : (projectionSpace P s).Point)
  | seeds (P : PrimeSpace)

def Request.space : Request → PrimeSpace
  | .scopeRows P .. | .select P .. | .masks P .. | .seeds P => P

def Request.boundedScope (bound : Nat) : Request → Prop
  | .scopeRows _ tables => ∀ T ∈ tables, T.selected.card ≤ bound
  | _ => True

/-- A listed prime with dimension zero remains in the header, but contributes
no scalars and imposes no divisibility condition on the arity. -/
def Request.valid (m k : Nat) (r : Request) : Prop :=
  BasicSpec.validArity r.space m ∧ r.boundedScope k

def Request.encode : Request → Word
  | .scopeRows P ts => TimeModelSpec.unary 6 ++ encodeSpace P ++
      encodeList (fun T => encodeSelected P T.selected ++
        encodeList (fun x => encodeVector x) T.rows) ts
  | .select P s x => TimeModelSpec.unary 7 ++ encodeSpace P ++ encodeSelected P s ++ encodeVector x
  | .masks P n owner values s x => TimeModelSpec.unary 8 ++ encodeSpace P ++ TimeModelSpec.unary n ++
      ((MembershipQuerySpec.coordinates P).flatMap fun c => TimeModelSpec.unary (owner c).val) ++
      ((List.finRange n).flatMap fun v => encodeList (fun x => encodeVector x) (values v)) ++
      encodeSelected P s ++ encodeVector x
  | .seeds P => TimeModelSpec.unary 9 ++ encodeSpace P

def Request.result : Request → Word
  | .scopeRows _ ts => true :: encodeList encodeEquation (initialEquations ts)
  | .select _ s x => true :: encodeVector (project s x)
  | .masks _ n owner values s x =>
    true :: (List.finRange n).flatMap (fun v => encodeList (fun b => [b]) (ScopedFieldWordsSpec.masks owner values s x v))
  | .seeds P => true :: encodeList (fun x => encodeVector x) (MembershipQuerySpec.seeds P)

def WordSubroutine : Prop :=
  ∀ (m k : Nat), 3 ≤ m →
    ∃ run : Word → Word, TimeModelSpec.polyTime id id run ∧
      (∀ r : Request, r.valid m k → run r.encode = r.result) ∧
      (∀ w, (¬ ∃ r : Request, r.valid m k ∧ r.encode = w) → run w = [])

def InitialAgreement : Prop :=
  ∀ {m : Nat} {V : Type v} [Fintype V] [LinearOrder V]
    {D : V → Type u} [∀ x, Fintype (D x)] [∀ x, DecidableEq (D x)]
    {A : ∀ x, Algebra (OperationIdentitiesSpec.signature m) (D x)}
    (Q : ∀ x, LinearQuotient (A x))
    (P : ProductPresentation fun x => (Q x).space) (tables : List (ExplicitTable D)),
    initialEquations (P := P.space.toPrimeSpace) (tables.map fun (T : ExplicitTable D) =>
      { selected := scopeCoordinates P T.scope
        rows := (scopeQuotientRows Q P T).toList }) =
      initialRows Q P tables

def MasksAgreement : Prop :=
  ∀ {m : Nat} {V : Type v} [Fintype V] [LinearOrder V]
    {D : V → Type u} [∀ x, Fintype (D x)] [∀ x, DecidableEq (D x)]
    {A : ∀ x, Algebra (OperationIdentitiesSpec.signature m) (D x)}
    (Q : ∀ x, LinearQuotient (A x))
    (P : ProductPresentation fun x => (Q x).space)
    (s : Finset P.space.Coordinate) (x : (projectionSpace P.space.toPrimeSpace s).Point)
    (n : Nat) (order : Fin n ≃ V) (values : ∀ i, List (D (order i))),
    let owner := fun c : P.space.Coordinate => order.symm (P.coordinates c).1
    let grouped := fun i : Fin n => (values i).map fun a =>
      P.coordinateIso (Function.update (0 : ∀ y, (Q y).space.Point) (order i)
        (quotientMap (Q (order i)) a))
    ∀ i, masks owner grouped s x i =
      (values i).map fun a => decide (a ∈ scalarCaps Q P s x (order i))

def FullMasksAgreement : Prop :=
  ∀ {m : Nat} {V : Type v} [Fintype V] [LinearOrder V]
    {D : V → Type u} [∀ x, Fintype (D x)] [∀ x, DecidableEq (D x)]
    {A : ∀ x, Algebra (OperationIdentitiesSpec.signature m) (D x)}
    (F : ParameterFamily A) (P : ProductPresentation fun x => (F.quotients x).space)
    (x : F.space.Point) (n : Nat) (order : Fin n ≃ V) (values : ∀ i, List (D (order i))),
    let owner := fun c : P.space.Coordinate => order.symm (P.coordinates c).1
    let grouped := fun i : Fin n => (values i).map fun a =>
      P.coordinateIso (Function.update (0 : ∀ y, (F.quotients y).space.Point) (order i)
        (quotientMap (F.quotients (order i)) a))
    ∀ i, masks owner grouped Finset.univ (project Finset.univ (P.coordinateIso (F.parametrization x))) i =
      (values i).map fun a => decide (a ∈ fibers F x (order i))

def ScopeBound : Prop :=
  ∀ {m : Nat} {V : Type v} [DecidableEq V]
    {G : V → PrimeLinearSpace m} (P : ProductPresentation G) (s : Finset V)
    (b : Nat), (∀ x ∈ s, Fintype.card (G x).Coordinate ≤ b) →
      (scopeCoordinates P s).card ≤ s.card * b

end TopicsUA.CSP.Runtime.ScopedFieldWordsSpec
