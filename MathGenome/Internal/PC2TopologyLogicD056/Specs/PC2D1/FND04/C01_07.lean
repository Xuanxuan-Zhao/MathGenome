import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.C01_04
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod

namespace PC2D1.FND04.Search
open FirstOrder PC2D1.FND04.FOL Sequents ProofHeight
universe u v
variable {L : Language.{u,v}}

def parts : Pure L → List (Pure L)
  | .conj A B => .conj A B :: parts A ++ parts B
  | .disj A B => .disj A B :: parts A ++ parts B
  | .imp A B => .imp A B :: parts A ++ parts B
  | .all x A => .all x A :: parts A
  | .ex x A => .ex x A :: parts A
  | A => [A]

def plain : Pure L → Prop
  | .all .. | .ex .. => False
  | _ => True

def PropContext (Γ : Context L) := ∀ A ∈ Γ, ∀ B ∈ parts A, plain B

variable [DecidableEq (Pure L)]

def pool (l : List (Pure L)) := (l.flatMap parts).dedup

def sizeK (s : List (Pure L)) := 4 ^ s.toFinset.card
def sizeJ (s : List (Pure L)) := s.toFinset.card * 2 ^ s.toFinset.card

def pairProof {α β γ : Type*} (f : α → β → γ) (x : Option α) (y : Option β) :=
  x.bind fun a => y.map (f a)

abbrev TableK (L : Language.{u,v}) [DecidableEq (Pure L)] (b : Bool) :=
  (Γ Δ : Context L) → Option (LK b Γ Δ)
abbrev TableJ (L : Language.{u,v}) [DecidableEq (Pure L)] (b : Bool) :=
  (Γ : Context L) → (C : Pure L) → Option (LJ b Γ C)

variable {b : Bool}

def leftK (t : TableK L b) (Γ Δ : Context L) : Pure L → Option (LK b Γ Δ)
  | .conj A B => if h : Formula.conj A B ∈ Γ then
      (t (insert A (insert B Γ)) Δ).map (.conjL h) else none
  | .disj A B => if h : Formula.disj A B ∈ Γ then
      pairProof (.disjL h) (t (insert A Γ) Δ) (t (insert B Γ) Δ) else none
  | .imp A B => if h : Formula.imp A B ∈ Γ then
      pairProof (.impL h) (t Γ (insert A Δ)) (t (insert B Γ) Δ) else none
  | _ => none

def rightK (t : TableK L b) (Γ Δ : Context L) : Pure L → Option (LK b Γ Δ)
  | .conj A B => if h : Formula.conj A B ∈ Δ then
      pairProof (.conjR h) (t Γ (insert A Δ)) (t Γ (insert B Δ)) else none
  | .disj A B => if h : Formula.disj A B ∈ Δ then
      (t Γ (insert A (insert B Δ))).map (.disjR h) else none
  | .imp A B => if h : Formula.imp A B ∈ Δ then
      (t (insert A Γ) (insert B Δ)).map (.impR h) else none
  | _ => none

def leftJ (t : TableJ L b) (Γ : Context L) (C : Pure L) : Pure L → Option (LJ b Γ C)
  | .conj A B => if h : Formula.conj A B ∈ Γ then
      (t (insert A (insert B Γ)) C).map (.conjL h) else none
  | .disj A B => if h : Formula.disj A B ∈ Γ then
      pairProof (.disjL h) (t (insert A Γ) C) (t (insert B Γ) C) else none
  | .imp A B => if h : Formula.imp A B ∈ Γ then
      pairProof (.impL h) (t Γ A) (t (insert B Γ) C) else none
  | _ => none

def rightJ (t : TableJ L b) (Γ : Context L) : (C : Pure L) → Option (LJ b Γ C)
  | .conj A B => pairProof .conjR (t Γ A) (t Γ B)
  | .disj A B => ((t Γ A).map (.disjR₁)).or ((t Γ B).map (.disjR₂))
  | .imp A B => (t (insert A Γ) B).map (.impR)
  | _ => none

/-- Tables are functions evaluated on demand. A mark stores its entire tree. -/
def roundK (b : Bool) (s : List (Pure L)) : Nat → TableK L b
  | 0 => fun Γ Δ => if h : closes Γ Δ then some (.leaf h) else none
  | n+1 => fun Γ Δ =>
    let t := roundK b s n
    (t Γ Δ).or ((s.findSome? (leftK t Γ Δ)).or (s.findSome? (rightK t Γ Δ)))

def roundJ (b : Bool) (s : List (Pure L)) : Nat → TableJ L b
  | 0 => fun Γ C => if h : closes Γ {C} then some (.leaf h) else none
  | n+1 => fun Γ C =>
    let t := roundJ b s n
    (t Γ C).or ((s.findSome? (leftJ t Γ C)).or (rightJ t Γ C))

namespace Expected

/-- l lists the entries on both sides, in arbitrary order with duplicates allowed. -/
def classicalSearch : Prop := ∀ {L : Language.{u,v}} [DecidableEq (Pure L)]
    (Γ Δ : Context L) (l : List (Pure L)), l.toFinset = Γ ∪ Δ →
    PropContext (Γ ∪ Δ) →
    let s := pool l
    ((roundK true s (sizeK s) Γ Δ).isSome ↔ Nonempty (LK true Γ Δ)) ∧
    (∀ (p : LK true Γ Δ) (r : Nat), rankK p ≤ r → ∀ b : Bool,
      (roundK b s (min (sizeK s) (bound r p.height)) Γ Δ).isSome) ∧
    (∀ (p : LKFree Γ Δ) (b : Bool),
      (roundK b s (min (sizeK s) p.height) Γ Δ).isSome)

def intuitionisticSearch : Prop := ∀ {L : Language.{u,v}} [DecidableEq (Pure L)]
    (Γ : Context L) (C : Pure L) (l : List (Pure L)), l.toFinset = insert C Γ →
    PropContext (insert C Γ) →
    let s := pool l
    ((roundJ true s (sizeJ s) Γ C).isSome ↔ Nonempty (LJ true Γ C)) ∧
    (∀ (p : LJ true Γ C) (r : Nat), rankJ p ≤ r → ∀ b : Bool,
      (roundJ b s (min (sizeJ s) (bound r p.height)) Γ C).isSome) ∧
    (∀ (p : LJFree Γ C) (b : Bool),
      (roundJ b s (min (sizeJ s) p.height) Γ C).isSome)

end Expected
end PC2D1.FND04.Search
