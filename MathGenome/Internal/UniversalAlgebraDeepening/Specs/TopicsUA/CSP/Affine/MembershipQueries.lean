import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Affine.Basic
import Mathlib.Data.Finset.Sort

/-! Oracle access and the specification of affine equation reconstruction. -/

namespace TopicsUA.CSP.Affine.MembershipQuerySpec

open scoped BigOperators

/-- A deterministic adaptive computation. The only access to membership is
through a query, whose two continuations correspond to the two answers. -/
inductive Program (P : PrimeSpace) (α : Type) where
  | done (result : α)
  | ask (point : P.Point) (next : Bool → Program P α)

/-- Interpret a program with an oracle, recording the number of calls on its path. -/
def Program.run {P : PrimeSpace} {α : Type} (oracle : P.Point → Bool) :
    Program P α → α × ℕ
  | .done output => (output, 0)
  | .ask x next =>
    let result := (next (oracle x)).run oracle
    (result.1, result.2 + 1)

/-- The equation `∑ i, coefficient i * (x p i - anchor i) = 1` in a single block. -/
structure RecoveredEquation (P : PrimeSpace) where
  prime : P.primes
  coefficient : P.Block prime
  anchor : P.Block prime

def RecoveredEquation.points {P : PrimeSpace} (e : RecoveredEquation P) : Set P.Point :=
  {x | ∑ i, e.coefficient i * (x e.prime i - e.anchor i) = 1}

/-- `none` reports emptiness and `some e` returns the recovered equation. -/
abbrev Result (P : PrimeSpace) := Option (RecoveredEquation P)

def Correct {P : PrimeSpace} (E : Set P.Point) : Result P → Prop
  | none => E = ∅
  | some e => e.points = E ∧ ∃ i, e.coefficient i ≠ 0

def budget (P : PrimeSpace) : ℕ := 1 + ∑ c : P.Coordinate, c.1.val

section Procedure

variable {P : PrimeSpace}

def collect {α β : Type} (point : α → P.Point) (answer : Bool)
    (entries : List α) (next : List α → Program P β) : Program P β :=
  match entries with
  | [] => next []
  | a :: rest => .ask (point a) fun b =>
      collect point answer rest fun kept => next (if b == answer then a :: kept else kept)

def coordinates (P : PrimeSpace) : List P.Coordinate :=
  (Finset.univ : Finset P.primes).sort.flatMap fun p =>
    (List.finRange (P.dimension p)).map fun i => ⟨p, i⟩

def scalars (P : PrimeSpace) (p : P.primes) : List (P.Scalar p) :=
  (List.finRange p.val).map fun a => (a.val : ZMod p.val)

def replace (t : P.Point) (c : P.Coordinate) (a : P.Scalar c.1) : P.Point :=
  Function.update t c.1 (Function.update (t c.1) c.2 a)

def seeds (P : PrimeSpace) : List P.Point :=
  0 :: (coordinates P).map (BasicSpec.unit P)

def moves (t : P.Point) : List (P.Coordinate × P.Point) :=
  (coordinates P).flatMap fun c =>
    ((scalars P c.1).erase (t c.1 c.2)).map fun a => (c, replace t c a)

def readCoefficient (t : P.Point) (hits : List (P.Coordinate × P.Point))
    (p : P.primes) (i : Fin (P.dimension p)) : P.Scalar p :=
  match hits.find? (fun entry => decide (entry.1 = ⟨p, i⟩)) with
  | none => 0
  | some hit => (hit.2 p i - t p i)⁻¹

def readEquation (t : P.Point) (hits : List (P.Coordinate × P.Point)) : Result P :=
  match hits with
  | [] => none
  | hit :: _ =>
    let p := hit.1.1
    some ⟨p, readCoefficient t hits p, t p⟩

/-- Query zero and the unit vectors, then test all changes in a single coordinate
of the first point receiving a negative answer. -/
def recoveryProgram (P : PrimeSpace) : Program P (Result P) :=
  collect id false (seeds P) fun missing =>
    match missing with
    | [] => .done none
    | t :: _ => collect Prod.snd true (moves t) fun hits => .done (readEquation t hits)

end Procedure

def RecoveryProgramType := ∀ P : PrimeSpace, Program P (Result P)

def reconstruction : Prop :=
  ∀ P : PrimeSpace,
    (∀ oracle : P.Point → Bool, ((recoveryProgram P).run oracle).2 ≤ budget P) ∧
    ∀ (E : Set P.Point), (E = ∅ ∨ (E ≠ Set.univ ∧ BasicSpec.isAffineOfCodimension E 1)) →
      ∀ oracle : P.Point → Bool, (∀ x, oracle x = true ↔ x ∈ E) →
        Correct E ((recoveryProgram P).run oracle).1

end TopicsUA.CSP.Affine.MembershipQuerySpec
