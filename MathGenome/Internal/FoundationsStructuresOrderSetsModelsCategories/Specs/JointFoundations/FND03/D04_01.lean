import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.SortedLos

namespace JointFoundations.FND03.Sorted
universe u v w z

/-- Finite type expressions. Binary tagged sums iterate to any nonempty
finite disjoint union, including before another powerset step. -/
inductive Level where
  | base
  | power (a : Level)
  | sum (a b : Level)

def Level.carrier (S : Type w) : Level → Type w
  | .base => S
  | .power a => Set (carrier S a)
  | .sum a b => Sum (carrier S a) (carrier S b)

instance levelNonempty (S : Type w) [Nonempty S] (a : Level) : Nonempty (Level.carrier S a) := by
  induction a with
  | base => exact ‹Nonempty S›
  | power a => exact ⟨(∅ : Set (Level.carrier S a))⟩
  | sum a b ha _ => exact ⟨Sum.inl (Classical.choice ha)⟩

/-- Include all binary predicates so that designated membership, including
membership through tags, can be selected without restrictions. -/
inductive LevelRel (S : Type w) {n : ℕ} (d : Fin n → Level) :
    (k : ℕ) → (Fin k → Fin n) → Type w
  | pred (s t : Fin n) (R : Level.carrier S (d s) → Level.carrier S (d t) → Prop) :
      LevelRel S d 2 (pairSort s t)

def levelLanguage (S : Type w) {n : ℕ} (d : Fin n → Level) : Signature.{0,w} where
  S := Fin n
  Func := fun _ _ _ => PEmpty
  Rel := LevelRel S d

def levelModel (S : Type w) [Nonempty S] {n : ℕ} (d : Fin n → Level) :
    Model (levelLanguage S d) where
  D s := Level.carrier S (d s)
  inhabitedSort s := levelNonempty S (d s)
  func := fun f => nomatch f
  rel := by
    intro k a R
    change LevelRel S d k a at R
    cases R with
    | pred s t P => exact fun x => P (x 0) (x 1)

/-- Ordinary membership when the designated higher type is a powerset. -/
def levelMem (S : Type w) {n : ℕ} (d : Fin n → Level) (s t : Fin n)
    (h : d t = .power (d s)) : LevelRel S d 2 (pairSort s t) :=
  .pred s t fun x A => x ∈ (show Set (Level.carrier S (d s)) from
    cast (congrArg (Level.carrier S) h) A)

variable {L : Signature.{u,v}} {V : Type z} {τ : V → L.S} {Γ : List L.S} {s : L.S}

/-- The guard is written in the extended context, typically x ∈ A with
x the newest variable. Allowing any guard also covers tagged membership. -/
def BFormula.bex (g p : BFormula L τ (s :: Γ)) : BFormula L τ Γ := .ex s (g.conj p)
def BFormula.ball (g p : BFormula L τ (s :: Γ)) : BFormula L τ Γ := .all s (g.imp p)

end JointFoundations.FND03.Sorted

open JointFoundations.FND03.Sorted Filter
namespace Specs.JointFoundations.FND03.Sorted
universe u v w z i

def elementaryStar_type : Prop :=
  ∀ {L : Signature.{u,v}} {I : Type i} (U : Ultrafilter I) (M : Model.{u,v,w} L)
    {V : Type z} {τ : V → L.S} (φ : Formula L τ) (ρ : Assignment M τ),
    (∀ s, Function.Injective (diagonal U (S := M.D s))) ∧
    (Holds (ultrapower U M) φ (fun x => diagonal U (ρ x)) ↔ Holds M φ ρ)

def faithfulRepresentation_type : Prop :=
  ∀ {I : Type i} (U : Ultrafilter I) {S : Type w} [Nonempty S],
    Function.Injective (represented U (S := S)) ∧
    ∀ (x : I → S) (A : I → Set S),
      starClass U x ∈ represented U (starClass U A) ↔ ∀ᶠ j in U.toFilter, x j ∈ A j

def internalBoolean_type : Prop :=
  ∀ {I : Type i} (U : Ultrafilter I) {S : Type w},
    Internal U (∅ : Set (Star U S)) ∧ Internal U (Set.univ : Set (Star U S)) ∧
    ∀ A : Set (Star U S), Internal U A → Internal U Aᶜ ∧
      ∀ B, Internal U B → Internal U (A ∩ B) ∧ Internal U (A ∪ B)

def internalDefinable_type : Prop :=
  ∀ {L : Signature.{u,v}} {I : Type i} (U : Ultrafilter I) (M : Model.{u,v,w} L)
    {V : Type z} {τ : V → L.S} {s : L.S} (φ : Formula L (extend τ s))
    (ρ : Assignment (ultrapower U M) τ),
    Internal U {x : Star U (M.D s) | Holds (ultrapower U M) φ (push _ ρ (s := s) x)}

def boundedSemantics_type : Prop :=
  ∀ {L : Signature.{u,v}} (M : Model.{u,v,w} L) {V : Type z} {τ : V → L.S}
    (ρ : Assignment M τ) {Γ : List L.S} {s : L.S} (η : Bound M Γ)
    (g p : BFormula L τ (s :: Γ)),
    (Satisfies M ρ (g.bex p) η ↔ ∃ x : M.D s,
      Satisfies M ρ g (cons M x η) ∧ Satisfies M ρ p (cons M x η)) ∧
    (Satisfies M ρ (g.ball p) η ↔ ∀ x : M.D s,
      Satisfies M ρ g (cons M x η) → Satisfies M ρ p (cons M x η))

def levelTransfer_type : Prop :=
  ∀ {I : Type i} (U : Ultrafilter I) (S : Type w) [Nonempty S] {n : ℕ}
    (d : Fin n → Level) {V : Type z} {τ : V → Fin n}
    (φ : Formula (levelLanguage S d) τ) (ρ : Assignment (levelModel S d) τ),
    Holds (ultrapower U (levelModel S d)) φ (fun x => diagonal U (ρ x)) ↔
      Holds (levelModel S d) φ ρ

end Specs.JointFoundations.FND03.Sorted
