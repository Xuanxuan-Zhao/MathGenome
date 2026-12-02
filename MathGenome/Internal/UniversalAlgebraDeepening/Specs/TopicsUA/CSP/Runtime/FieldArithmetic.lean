import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.TimeModel
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.FiniteCSPDecisionProcedure

/-! Word interface for the prime-field part of the fixed-template solver. -/

namespace TopicsUA.CSP.Runtime.FieldArithmeticSpec

open Affine Affine.BasicSpec Affine.LiftingQueriesSpec
open scoped BigOperators
open UniversalAlgebra

universe u v

abbrev Word := TimeModelSpec.Word
abbrev Dimensions (P : PrimeSpace) := P.primes → Nat
abbrev Vector (P : PrimeSpace) (n : Dimensions P) := ∀ p : P.primes, Fin (n p) → P.Scalar p

structure Matrix (K : Type) (a b : Nat) where
  offset : Fin b → K
  coeff : Fin b → Fin a → K

def Matrix.eval {K : Type} [CommSemiring K] {a b : Nat}
    (M : Matrix K a b) (x : Fin a → K) : Fin b → K :=
  fun i => M.offset i + ∑ j, M.coeff i j * x j

def Matrix.compose {K : Type} [CommSemiring K] {a b c : Nat}
    (M : Matrix K b c) (N : Matrix K a b) : Matrix K a c :=
  ⟨M.eval N.offset, fun i j => ∑ k, M.coeff i k * N.coeff k j⟩

def Matrix.ofLinear {K : Type} [Field K] {a b : Nat}
    (offset : Fin b → K) (f : (Fin a → K) →ₗ[K] (Fin b → K)) : Matrix K a b :=
  ⟨offset, fun i j => f (Pi.single j 1) i⟩

abbrev Dense (P : PrimeSpace) (a b : Dimensions P) :=
  ∀ p : P.primes, Matrix (P.Scalar p) (a p) (b p)

def chartMatrix {P : PrimeSpace} (C : Chart P) :
    Dense P (projectionSpace P C.free).dimension P.dimension :=
  fun p => Matrix.ofLinear (C.base p) (C.linear p)

def pulledRow {P : PrimeSpace} {a : Dimensions P}
    (M : Dense P a P.dimension) (e : Equation P) :
    Equation (⟨P.primes, P.isPrime, a⟩ : PrimeSpace) :=
  let S : PrimeSpace := ⟨P.primes, P.isPrime, a⟩
  match e with
  | .identity => .identity
  | .contradiction => .contradiction
  | .linear p f _ rhs =>
    FiniteDecisionSpec.makeEquation S p
      (rowFunctional (P := S) p (fun j => f (fun i => (M p).coeff i j)))
      (rhs - f (M p).offset)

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

def encodeVector {P : PrimeSpace} {n : Dimensions P} (x : Vector P n) : Word :=
  (Finset.univ : Finset P.primes).sort.flatMap fun p =>
    (List.finRange (n p)).flatMap fun i => TimeModelSpec.unary (x p i).val

def encodeDimensions (P : PrimeSpace) (n : Dimensions P) : Word :=
  (Finset.univ : Finset P.primes).sort.flatMap fun p => TimeModelSpec.unary (n p)

def encodeSpace (P : PrimeSpace) : Word :=
  encodeList (fun p : P.primes => TimeModelSpec.unary p.val ++ TimeModelSpec.unary (P.dimension p))
    (Finset.univ : Finset P.primes).sort

def encodeSelected (P : PrimeSpace) (s : Finset P.Coordinate) : Word :=
  (MembershipQuerySpec.coordinates P).map fun c => decide (c ∈ s)

def encodeDense {P : PrimeSpace} {a b : Dimensions P} (M : Dense P a b) : Word :=
  (Finset.univ : Finset P.primes).sort.flatMap fun p =>
    (List.finRange (b p)).flatMap fun i =>
      TimeModelSpec.unary ((M p).offset i).val ++
        (List.finRange (a p)).flatMap fun j => TimeModelSpec.unary ((M p).coeff i j).val

def encodeEquation {P : PrimeSpace} : Equation P → Word
  | .identity => [false, false]
  | .contradiction => [false, true]
  | .linear p f _ rhs =>
    true :: (TimeModelSpec.unary p.val ++ TimeModelSpec.unary rhs.val ++
      (List.finRange (P.dimension p)).flatMap fun i => TimeModelSpec.unary (f (Pi.single i 1)).val)

def encodeChart {P : PrimeSpace} (C : Chart P) : Word :=
  encodeSelected P C.free ++ encodeDense (chartMatrix C)

inductive FieldOp
  | add | sub | mul | div | inv
  deriving DecidableEq

def FieldOp.code : FieldOp → Nat
  | .add => 0
  | .sub => 1
  | .mul => 2
  | .div => 3
  | .inv => 4

def FieldOp.eval {p : Nat} [Fact p.Prime] (op : FieldOp) (a b : ZMod p) : ZMod p :=
  match op with
  | .add => a + b
  | .sub => a - b
  | .mul => a * b
  | .div => a / b
  | .inv => a⁻¹

/-- Each constructor specifies one callable word routine. Dimension and ordinal
fields are unary bit strings. Prime and scalar fields range over fixed dictionaries. -/
inductive Request where
  | field (p : Nat) (prime : p.Prime) (op : FieldOp) (a b : ZMod p)
  | entry (P : PrimeSpace) (a : Dimensions P) (M : Dense P a P.dimension)
      (p : P.primes) (i : Fin (P.dimension p)) (j : Fin (a p))
  | eval (P : PrimeSpace) (a : Dimensions P) (M : Dense P a P.dimension) (x : Vector P a)
  | compose (P : PrimeSpace) (a b : Dimensions P) (M : Dense P b P.dimension) (N : Dense P a b)
  | eliminate (P : PrimeSpace) (rows : List (Equation P))
  | pull (P : PrimeSpace) (a : Dimensions P) (M : Dense P a P.dimension) (e : Equation P)
  | scopeRows (P : PrimeSpace) (tables : List (ScopeRows P))
  | select (P : PrimeSpace) (s : Finset P.Coordinate) (x : P.Point)
  | masks (P : PrimeSpace) (n : Nat) (owner : P.Coordinate → Fin n)
      (values : Fin n → List P.Point) (s : Finset P.Coordinate) (x : (projectionSpace P s).Point)
  | seeds (P : PrimeSpace)

def Request.space : Request → Finset Nat
  | .field p .. => {p}
  | .entry P .. | .eval P .. | .compose P .. | .eliminate P .. | .pull P ..
  | .scopeRows P .. | .select P .. | .masks P .. | .seeds P => P.primes

def Request.boundedScope (bound : Nat) : Request → Prop
  | .scopeRows _ tables => ∀ T ∈ tables, T.selected.card ≤ bound
  | _ => True

/-- The scoped routines use the arity condition on actual scalar coordinates.
The field, matrix, and elimination routines use the fixed prime dictionary
for their headers. -/
def Request.valid (m k : Nat) (r : Request) : Prop :=
  (match r with
  | .scopeRows P .. | .select P .. | .masks P .. | .seeds P => BasicSpec.validArity P m
  | _ => ∀ p ∈ r.space, p ∣ m - 1) ∧ r.boundedScope k

def Request.encode : Request → Word
  | .field p _ op a b => TimeModelSpec.unary 0 ++ TimeModelSpec.unary p ++
      TimeModelSpec.unary op.code ++ TimeModelSpec.unary a.val ++ TimeModelSpec.unary b.val
  | .entry P a M p i j => TimeModelSpec.unary 1 ++ encodeSpace P ++ encodeDimensions P a ++
      encodeDense M ++ TimeModelSpec.unary p.val ++ TimeModelSpec.unary i.val ++ TimeModelSpec.unary j.val
  | .eval P a M x => TimeModelSpec.unary 2 ++ encodeSpace P ++ encodeDimensions P a ++
      encodeDense M ++ encodeVector x
  | .compose P a b M N => TimeModelSpec.unary 3 ++ encodeSpace P ++ encodeDimensions P a ++
      encodeDimensions P b ++ encodeDense M ++ encodeDense N
  | .eliminate P rows => TimeModelSpec.unary 4 ++ encodeSpace P ++ encodeList encodeEquation rows
  | .pull P a M e => TimeModelSpec.unary 5 ++ encodeSpace P ++ encodeDimensions P a ++
      encodeDense M ++ encodeEquation e
  | .scopeRows P ts => TimeModelSpec.unary 6 ++ encodeSpace P ++
      encodeList (fun T => encodeSelected P T.selected ++
        encodeList (fun x => encodeVector x) T.rows) ts
  | .select P s x => TimeModelSpec.unary 7 ++ encodeSpace P ++ encodeSelected P s ++ encodeVector x
  | .masks P n owner values s x => TimeModelSpec.unary 8 ++ encodeSpace P ++ TimeModelSpec.unary n ++
      ((MembershipQuerySpec.coordinates P).flatMap fun c => TimeModelSpec.unary (owner c).val) ++
      ((List.finRange n).flatMap fun v => encodeList (fun x => encodeVector x) (values v)) ++
      encodeSelected P s ++ encodeVector x
  | .seeds P => TimeModelSpec.unary 9 ++ encodeSpace P

/-- Every successful record has a nonempty output, including the zero-dimensional
record. The empty word is reserved for malformed inputs. -/
def Request.result : Request → Word
  | .field _ hp op a b =>
    letI : Fact _ := ⟨hp⟩
    true :: TimeModelSpec.unary (op.eval a b).val
  | .entry _ _ M p i j => true :: TimeModelSpec.unary ((M p).coeff i j).val
  | .eval _ _ M x => true :: encodeVector (fun p => (M p).eval (x p))
  | .compose _ _ _ M N => true :: encodeDense (fun p => (M p).compose (N p))
  | .eliminate P rows =>
    true :: (match LiftingQueriesSpec.eliminate P rows with | none => [false] | some C => true :: encodeChart C)
  | .pull _ _ M e => true :: encodeEquation (pulledRow M e)
  | .scopeRows _ ts => true :: encodeList encodeEquation (initialEquations ts)
  | .select _ s x => true :: encodeVector (project s x)
  | .masks _ n owner values s x =>
    true :: (List.finRange n).flatMap (fun v => encodeList (fun b => [b]) (FieldArithmeticSpec.masks owner values s x v))
  | .seeds P => true :: encodeList (fun x => encodeVector x) (MembershipQuerySpec.seeds P)

def WordSubroutine : Prop :=
  ∀ (m k : Nat), 3 ≤ m →
    ∃ run : Word → Word, TimeModelSpec.polyTime id id run ∧
      (∀ r : Request, r.valid m k → run r.encode = r.result) ∧
      (∀ w, (¬ ∃ r : Request, r.valid m k ∧ r.encode = w) → run w = [])

def ScalarWordSubroutine : Prop :=
  ∀ (m : Nat), 3 ≤ m →
    ∃ run : Word → Word, TimeModelSpec.polyTime id id run ∧
      (∀ p (hp : p.Prime) op a b, p ∣ m - 1 →
        run (Request.field p hp op a b).encode = (Request.field p hp op a b).result) ∧
      (∀ w, (¬ ∃ (p : Nat) (hp : p.Prime) (op : FieldOp) (a b : ZMod p), p ∣ m - 1 ∧
        (Request.field p hp op a b).encode = w) → run w = [])

def ChartEvaluation : Prop :=
  ∀ (P : PrimeSpace) (C : Chart P) (x : (projectionSpace P C.free).Point) (p : P.primes),
    (chartMatrix C p).eval (x p) = C.point x p

def Composition : Prop :=
  ∀ (P : PrimeSpace) (a b c : Dimensions P) (M : Dense P b c) (N : Dense P a b)
    (x : Vector P a) (p : P.primes), ((M p).compose (N p)).eval (x p) = (M p).eval ((N p).eval (x p))

/-- The stored matrix has one offset and one coefficient per input coordinate
in each output row, also when the input dimension is zero. -/
def DenseStorage : Prop :=
  ∀ {P : PrimeSpace} {a b : Dimensions P} (M : Dense P a b) (n bound : Nat),
    (∀ p : P.primes, p.val ≤ bound) → (∀ p, a p ≤ n) → (∀ p, b p ≤ n) →
      (encodeDense M).length ≤ P.primes.card * (n * ((n + 1) * bound))

def RefinementDimensions : Prop :=
  ∀ {m : Nat} {V : Type v} [Fintype V] [LinearOrder V] {D : V → Type u}
    {A : ∀ x, Algebra (OperationIdentitiesSpec.signature m) (D x)}
    (F G : ParameterFamily A) (round : LearningSpec.RoundResult F),
    FiniteDecisionSpec.affineRefinement F round = some G →
      ∃ h : G.space.primes = F.space.primes, ∀ p : F.space.primes,
        G.space.dimension ⟨p.val, Eq.mpr (congrArg (fun s : Finset Nat => p.val ∈ s) h)
          p.property⟩ ≤ F.space.dimension p

def PullAgreement : Prop :=
  ∀ {m : Nat} (P : PrimeLinearSpace m) (a : Dimensions P.toPrimeSpace)
    (ha : BasicSpec.validArity ⟨P.primes, P.isPrime, a⟩ m)
    (M : Dense P.toPrimeSpace a P.dimension)
    (φ : Hom (PrimeLinearSpace.mk ⟨P.primes, P.isPrime, a⟩ ha).algebraSpec P.algebraSpec)
    (_ : ∀ x p, φ x p = (M p).eval (x p)) (row : Equation P.toPrimeSpace),
    encodeEquation (pulledRow M row) = encodeEquation (FiniteDecisionSpec.pullRow φ row)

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

/-- Refining a family and retabulating its grouped map computes the same
parametrization, even after more than one elimination round. -/
def RefinementAgreement : Prop :=
  ∀ {m : Nat} {V : Type v} [Fintype V] [LinearOrder V]
    {D : V → Type u}
    {A : ∀ x, Algebra (OperationIdentitiesSpec.signature m) (D x)}
    (F : ParameterFamily A) (P : ProductPresentation fun x => (F.quotients x).space)
    (h : F.space.primes = P.space.primes),
    let a : Dimensions P.space.toPrimeSpace := fun p => F.space.dimension ⟨p.val, Eq.mpr (congrArg (fun s : Finset Nat => p.val ∈ s) h) p.property⟩
    ∀ (M : Dense P.space.toPrimeSpace a P.space.dimension),
      (∀ x p, P.coordinateIso (F.parametrization x) p =
        (M p).eval (x ⟨p.val, Eq.mpr (congrArg (fun s : Finset Nat => p.val ∈ s) h) p.property⟩)) →
      ∀ (rows : List (Equation F.space.toPrimeSpace))
        (C : Chart F.space.toPrimeSpace) (_hc : eliminate F.space.toPrimeSpace rows = some C)
        (x : (projectionSpace F.space.toPrimeSpace C.free).Point)
        (p : P.space.primes),
        (((M p).compose (chartMatrix C ⟨p.val, Eq.mpr (congrArg (fun s : Finset Nat => p.val ∈ s) h) p.property⟩)).eval
            (x ⟨p.val, Eq.mpr (congrArg (fun s : Finset Nat => p.val ∈ s) h) p.property⟩)) =
          P.coordinateIso (F.parametrization (chartHom F.space C x)) p ∧
        FiniteDecisionSpec.refineFamily F rows =
          some ⟨selectLinear F.space C.free, F.quotients,
            F.parametrization.comp (chartHom F.space C)⟩

end TopicsUA.CSP.Runtime.FieldArithmeticSpec
