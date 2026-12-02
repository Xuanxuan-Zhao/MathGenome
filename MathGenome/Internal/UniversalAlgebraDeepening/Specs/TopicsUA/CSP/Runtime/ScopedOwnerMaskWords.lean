import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.TimeModel
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.AffineLiftingQueries

/-! The unary tag 8 interface for full and partial quotient-value tests. -/

namespace TopicsUA.CSP.Runtime.ScopedOwnerMaskWordsSpec

open Affine Affine.BasicSpec Affine.LiftingQueriesSpec
open TimeModelSpec (unary)

abbrev Word := TimeModelSpec.Word

def encodeList {α : Type*} (encode : α → Word) (xs : List α) : Word :=
  unary xs.length ++ xs.flatMap encode

def encodeSpace (P : PrimeSpace) : Word :=
  encodeList (fun p : P.primes => unary p.val ++ unary (P.dimension p))
    (Finset.univ : Finset P.primes).sort

def encodeVector {P : PrimeSpace} {n : P.primes → Nat}
    (x : (∀ p : P.primes, Fin (n p) → P.Scalar p)) : Word :=
  (Finset.univ : Finset P.primes).sort.flatMap fun p =>
    (List.finRange (n p)).flatMap fun i => unary (x p i).val

def encodeSelected (P : PrimeSpace) (s : Finset P.Coordinate) : Word :=
  (MembershipQuerySpec.coordinates P).map fun c => decide (c ∈ s)

/-- Test only the selected scalars owned by the ordinal of this candidate. -/
def masks {P : PrimeSpace} {n : Nat} (owner : P.Coordinate → Fin n)
    (values : Fin n → List P.Point) (s : Finset P.Coordinate)
    (x : (projectionSpace P s).Point) : Fin n → List Bool :=
  fun v => (values v).map fun a => decide (∀ p (i : Fin ((projectionSpace P s).dimension p)),
    owner ⟨p, (selectIndex P s p i).val⟩ = v →
      a p (selectIndex P s p i).val = x p i)

/-- Lists enumerate owners in ordinal order and retain the stored order of
values at each owner. The target uses the selected coordinates in sorted order. -/
structure Request where
  space : PrimeSpace
  ownerCount : Nat
  owner : space.Coordinate → Fin ownerCount
  values : Fin ownerCount → List space.Point
  selected : Finset space.Coordinate
  target : (projectionSpace space selected).Point

def Request.valid (m : Nat) (r : Request) : Prop :=
  validArity r.space m

def Request.encodeBody (r : Request) : Word :=
  unary r.ownerCount ++
    ((MembershipQuerySpec.coordinates r.space).flatMap fun c => unary (r.owner c).val) ++
    ((List.finRange r.ownerCount).flatMap fun v => encodeList (fun x => encodeVector x) (r.values v)) ++
    encodeSelected r.space r.selected ++ encodeVector r.target

def Request.encode (r : Request) : Word :=
  unary 8 ++ encodeSpace r.space ++ r.encodeBody

def Request.result (r : Request) : Word :=
  true :: (List.finRange r.ownerCount).flatMap
    (fun v => encodeList (fun b => [b]) (masks r.owner r.values r.selected r.target v))

def WordSubroutine : Prop :=
  ∀ m : Nat, 3 ≤ m →
    ∃ run : Word → Word, TimeModelSpec.polyTime id id run ∧
      (∀ r : Request, r.valid m → run r.encode = r.result) ∧
      (∀ w, (¬ ∃ r : Request, r.valid m ∧ r.encode = w) → run w = [])

end TopicsUA.CSP.Runtime.ScopedOwnerMaskWordsSpec
