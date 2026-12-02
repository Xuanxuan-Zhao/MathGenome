import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.TimeModel
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.AffineLiftingQueries

namespace TopicsUA.CSP.Runtime.ScopedInitialWordsSpec

open Affine Affine.BasicSpec Affine.LiftingQueriesSpec

abbrev Word := TimeModelSpec.Word

/-- Rows use the selected coordinates in the ambient block and coordinate order. -/
structure ScopeRows (P : PrimeSpace) where
  selected : Finset P.Coordinate
  rows : List (projectionSpace P selected).Point

/-- The table is a set for reconstruction. The outer list and the order of the
reconstructed equations within each table are retained. -/
def initialEquations {P : PrimeSpace} (tables : List (ScopeRows P)) : List (Equation P) :=
  tables.flatMap fun T => (finiteRowEquations T.rows.toFinset).map (extendEquation T.selected)

def encodeList {α : Type*} (encode : α → Word) (xs : List α) : Word :=
  TimeModelSpec.unary xs.length ++ xs.flatMap encode

def encodeVector {P : PrimeSpace} {n : P.primes → Nat}
    (x : ∀ p : P.primes, Fin (n p) → P.Scalar p) : Word :=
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
      (List.finRange (P.dimension p)).flatMap fun i =>
        TimeModelSpec.unary (f (Pi.single i 1)).val)

def valid (m k : Nat) (P : PrimeSpace) (tables : List (ScopeRows P)) : Prop :=
  validArity P m ∧ ∀ T ∈ tables, T.selected.card ≤ k

def encodeRequest (P : PrimeSpace) (tables : List (ScopeRows P)) : Word :=
  TimeModelSpec.unary 6 ++ encodeSpace P ++
    encodeList (fun T => encodeSelected P T.selected ++
      encodeList (fun x => encodeVector x) T.rows) tables

def encodeResult {P : PrimeSpace} (tables : List (ScopeRows P)) : Word :=
  true :: encodeList encodeEquation (initialEquations tables)

/-- An actual finite-alphabet bit machine on all words, including invalid requests. -/
def WordSubroutine : Prop :=
  ∀ (m k : Nat), 3 ≤ m →
    ∃ run : Word → Word, TimeModelSpec.polyTime id id run ∧
      (∀ (P : PrimeSpace) (tables : List (ScopeRows P)), valid m k P tables →
        run (encodeRequest P tables) = encodeResult tables) ∧
      (∀ w, (¬ ∃ (P : PrimeSpace) (tables : List (ScopeRows P)),
        valid m k P tables ∧ encodeRequest P tables = w) → run w = [])

end TopicsUA.CSP.Runtime.ScopedInitialWordsSpec
