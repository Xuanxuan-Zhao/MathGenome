import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.SortedTransport

namespace JointFoundations.FND03.Sorted
universe u v w z i
variable {L : Signature.{u,v}} {V : Type i} {τ : V → L.S}

abbrev Sentence (L : Signature) := Formula L (fun x : Empty => x.elim)
abbrev Theory (L : Signature) := Set (Sentence L)
def Models (M : Model L) (T : Theory L) :=
  ∀ p ∈ T, Holds M p (fun x => x.elim)

def QF : ∀ {Γ}, BFormula L τ Γ → Prop
  | _, .imp p q => QF p ∧ QF q
  | _, .ex _ _ => False
  | _, _ => True

variable {M : Model.{u,v,w} L} {N : Model.{u,v,z} L}

def Embeds (f : Map M N) : Prop :=
  (∀ s, Function.Injective (f s)) ∧
  (∀ {n a s} (F : L.Func n a s) (x : Assignment M a),
    f s (M.func F x) = N.func F (fun j => f _ (x j))) ∧
  (∀ {n a} (R : L.Rel n a) (x : Assignment M a),
    M.rel R x ↔ N.rel R (fun j => f _ (x j)))

def QFAgree (a : Assignment M τ) (b : Assignment N τ) :=
  ∀ p : Formula L τ, QF p → (Holds M p a ↔ Holds N p b)

/-- The variables indexed by B are quantified simultaneously. -/
def Block (M : Model L) (p : Formula L τ) (B : Set V) (a : Assignment M τ) :=
  ∃ b : Assignment M τ, (∀ j ∉ B, b j = a j) ∧ Holds M p b

def ReflectsBlocks (f : Map M N) :=
  ∀ (n : ℕ) (a : Fin n → L.S) (p : Formula L a), QF p →
    ∀ (B : Set (Fin n)) (x : Assignment M a),
    Block N p B (fun j => f _ (x j)) → Block M p B x

/-- Select the defining formulas, for instance all formulas of a pure side. -/
abbrev Selection (L : Signature) := ∀ n (a : Fin n → L.S), Set (Formula L a)
def expanded (P : Selection L) : Signature where
  S := L.S
  Func n a s := ULift.{u} (L.Func n a s)
  Rel n a := L.Rel n a ⊕ (P n a)

def expand (P : Selection L) (M : Model L) : Model (expanded P) where
  D := M.D
  inhabitedSort := M.inhabitedSort
  func := fun {_ _ _} F => M.func F.down
  rel := fun {n a} R => Sum.elim (fun r => M.rel r) (fun p : P n a => Holds M p.val) R

end JointFoundations.FND03.Sorted
open JointFoundations.FND03.Sorted
namespace Specs.JointFoundations.FND03.Sorted
universe u v w z

def sortedQE_type : Prop :=
  ∀ {L : Signature.{u,v}} (T : Theory L),
    (∀ (M N : Model.{u,v,max u v w} L), Models M T → Models N T →
      ∀ (n : ℕ) (a : Fin n → L.S) (x : Assignment M a) (y : Assignment N a),
        QFAgree x y → Agree x y) →
    ∀ (n : ℕ) (a : Fin n → L.S) (p : Formula L a),
      ∃ q : Formula L a, QF q ∧ ∀ (M : Model.{u,v,max u v w} L), Models M T →
        ∀ x, Holds M q x ↔ Holds M p x

def sortedMC_type : Prop :=
  ∀ {L : Signature.{u,v}} (T : Theory L),
    (∀ (M N : Model.{u,v,max u v w} L), Models M T → Models N T →
      ∀ f : Map M N, Embeds f → Elementary f) ↔
    (∀ (M N : Model.{u,v,max u v w} L), Models M T → Models N T →
      ∀ f : Map M N, Embeds f → ReflectsBlocks f)

def expand_iff_type : Prop :=
  ∀ {L : Signature.{u,v}} (P : Selection L) {M : Model.{u,v,w} L} {N : Model.{u,v,z} L}
    (f : Map M N), Embeds (M := expand P M) (N := expand P N) f ↔
      Embeds f ∧ ∀ (n : ℕ) (a : Fin n → L.S) (p : Formula L a), p ∈ P n a →
        ∀ x, Holds M p x ↔ Holds N p (fun j => f _ (x j))

def pureExpansion_type : Prop :=
  ∀ {L : Signature.{u,v}} {M : Model.{u,v,w} L} {N : Model.{u,v,z} L}
    (f : Map M N), Embeds (M := expand (fun _ _ => Set.univ) M)
      (N := expand (fun _ _ => Set.univ) N) f ↔ Elementary f

def expansionTheory_type : Prop :=
  ∀ {L : Signature.{u,v}} (P : Selection L) (T : Theory L),
    ∃ U : Theory (expanded P), ∀ B : Model.{u,max u v,w} (expanded P),
      Models B U ↔ ∃ M : Model.{u,v,w} L, Models M T ∧ expand P M = B

def elementary_iff_named_type : Prop :=
  ∀ {L : Signature.{u,v}} {M : Model.{u,v,w} L} {N : Model.{u,v,z} L}
    (f : Map M N), Elementary f ↔
      ∀ (n : ℕ) (a : Fin n → L.S) (p : Formula L a) (x : Assignment M a),
        Holds M p x ↔ Holds N p (fun j => f _ (x j))

end Specs.JointFoundations.FND03.Sorted
