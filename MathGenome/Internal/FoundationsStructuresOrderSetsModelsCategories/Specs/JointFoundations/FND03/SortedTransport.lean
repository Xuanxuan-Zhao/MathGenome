import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Sorted
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Types

namespace JointFoundations.FND03.Sorted
open FirstOrder Cardinal
universe u v w z i k
variable {L : Signature.{u,v}}

inductive TaggedFunc (L : Signature.{u,v}) : ℕ → Type (max u v)
  | proj (s : L.S) : TaggedFunc L 1
  | op {n a s} (f : L.Func n a s) : TaggedFunc L n

def tagged (L : Signature) : Language where
  Functions := TaggedFunc L
  Relations n := Σ a, L.Rel n a

-- A projection fixes exactly the elements tagged with its sort.
abbrev project (L : Signature) {X : Type w} [H : (tagged L).Structure X]
    (s : L.S) (x : X) := H.funMap (TaggedFunc.proj s) (fun _ => x)

def Valid (L : Signature) (X : Type w) [(tagged L).Structure X] :=
  ∀ s (x : X), project L s (project L s x) = project L s x

def recover (L : Signature) (X : Type w) [Nonempty X] [H : (tagged L).Structure X]
    (h : Valid L X) : Model L where
  D s := {x : X // project L s x = x}
  inhabitedSort s := Nonempty.elim ‹Nonempty X› fun x => ⟨⟨_, h s x⟩⟩
  func := fun {_ _ s} f x => ⟨_, h s (H.funMap (TaggedFunc.op f) (fun j => (x j).val))⟩
  rel := fun {_ a} R x => H.RelMap ⟨a,R⟩ (fun j => (x j).val)

variable {V : Type i} {τ : V → L.S} {Γ : List L.S}

def projTerm {α : Type*} (s : L.S) (t : (tagged L).Term α) : (tagged L).Term α :=
  .func (TaggedFunc.proj s) (fun _ => t)

def translateTerm {α : Type*} (r : V → α) : ∀ {s}, Term L τ s → (tagged L).Term α
  | _, .var x => .var (r x)
  | s, .app f t => projTerm s (.func (TaggedFunc.op f) (fun j => translateTerm r (t j)))

def translate : ∀ {Γ}, BFormula L τ Γ → (tagged L).BoundedFormula V Γ.length
  | _, .bot => ⊥
  | _, .eq t r => .equal (translateTerm (Sum.map id Fin.rev) t)
      (translateTerm (Sum.map id Fin.rev) r)
  | _, .rel R t => .rel ⟨_,R⟩ (fun j => translateTerm (Sum.map id Fin.rev) (t j))
  | _, .imp p q => .imp (translate p) (translate q)
  | Γ, .ex s p =>
    let t : (tagged L).Term (V ⊕ Fin (Γ.length + 1)) := .var (.inr (Fin.last _))
    ((projTerm s t).bdEqual t ⊓ translate p).ex

variable {M : Model.{u,v,w} L} {N : Model.{u,v,z} L}

abbrev Map (M N : Model L) := ∀ s, M.D s → N.D s
def Agree (a : Assignment M τ) (b : Assignment N τ) :=
  ∀ p : Formula L τ, Holds M p a ↔ Holds N p b

abbrev names (M : Model L) : Assignment M (fun x : Element M => x.1) := fun x => x.2

def Elementary (f : Map M N) :=
  Agree (names M) (M := M) (N := N) (τ := fun x : Element M => x.1)
    (fun x => f x.1 x.2)

def MapsInto (f : Map N M) (A : Set (Element M)) :=
  ∀ x ∈ A, ∃ b, f x.1 b = x.2

abbrev Ambient (M : Model L) := Option (Element M)
def tag (M : Model L) (s : L.S) (x : M.D s) : Ambient M := some ⟨s,x⟩

end JointFoundations.FND03.Sorted

open JointFoundations.FND03.Sorted FirstOrder Cardinal
namespace Specs.JointFoundations.FND03.Sorted
universe u v w z i k
def encode_type : Prop := ∀ {L : Signature.{u,v}}
    (M : Model.{u,v,w} L),
  ∃ _ : (tagged L).Structure (Ambient M), Valid L (Ambient M) ∧
    (∀ s x, project L s x = x ↔ ∃ y, tag M s y = x) ∧
    ∀ (V : Type i) (τ : V → L.S) (p : Formula L τ) (a : Assignment M τ),
      (translate p).Realize (fun j => tag M (τ j) (a j)) (fun j => Fin.elim0 j) ↔ Holds M p a

def decode_type : Prop := ∀ {L : Signature.{u,v}} {V : Type i} {τ : V → L.S}
    (X : Type w) [Nonempty X] [(tagged L).Structure X]
    (h : Valid L X) (p : Formula L τ) (a : Assignment (recover L X h) τ),
    (translate p).Realize (fun j => (a j).val) (fun j => Fin.elim0 j) ↔ Holds (recover L X h) p a

def compact_type : Prop := ∀ {L : Signature.{u,v}} {V : Type i} {τ : V → L.S}
    (T : Set (Formula L τ)),
  (∀ q : Set (Formula L τ), q.Finite → q ⊆ T →
    ∃ (M : Model.{u,v,w} L) (a : Assignment M τ), ∀ p ∈ q, Holds M p a) →
  ∃ (M : Model.{u,v,max u v w i} L) (a : Assignment M τ), ∀ p ∈ T, Holds M p a

def diagram_type : Prop := ∀ {L : Signature.{u,v}} {M : Model.{u,v,w} L} {N : Model.{u,v,z} L}
    (f : Map M N),
  (∀ p : Formula L (fun x : Element M => x.1), Holds M p (names M) →
    Holds N p (fun x => f x.1 x.2)) ↔ Elementary f

def elementary_apply_type : Prop := ∀ {L : Signature.{u,v}} {M : Model.{u,v,w} L} {N : Model.{u,v,z} L} {V : Type i} {τ : V → L.S}
    (f : Map M N), Elementary f →
  ∀ (a : Assignment M τ), Agree (N := N) (τ := τ) a (fun j => f _ (a j))

def downward_type : Prop := ∀ {L : Signature.{u,v}} {M : Model.{u,v,w} L}
    (A : Set (Element M)),
  ∃ (N : Model.{u,v,max u w} L) (f : Map N M), Elementary f ∧ MapsInto f A ∧
    lift.{max u v} #(Element N) ≤
      max (max (lift.{max u w} (tagged L).card) (lift.{max u v} #A)) ℵ₀

def downwardSize_type : Prop := ∀ {L : Signature.{u,v}} {M : Model.{u,v,w} L}
    (A : Set (Element M)) (κ : Cardinal.{k}), ℵ₀ ≤ κ →
  lift.{k} (tagged L).card ≤ lift.{max u v} κ →
  lift.{k} #A ≤ lift.{max u w} κ → lift.{max u w} κ ≤ lift.{k} #(Element M) →
  ∃ (N : Model.{u,v,max u w} L) (f : Map N M), Elementary f ∧ MapsInto f A ∧
    lift.{k} #(Element N) = lift.{max u w} κ

def restrictSaturated_type : Prop := ∀ {L : Signature.{u,v}}
    (X : Type w) [Nonempty X] [(tagged L).Structure X]
    (h : Valid L X) (κ : Cardinal.{k}), IsSaturated_value (tagged L) X κ →
    Saturated (recover L X h) κ

def satExtension_type : Prop := ∀ {L : Signature.{u,v}}
    (M : Model.{u,v,w} L) (κ : Cardinal.{k}), ℵ₀ ≤ κ →
  ∃ (N : Model.{u,v,max u v w k} L) (f : Map M N), Elementary f ∧ Saturated N κ

def forth_type : Prop := ∀ {L : Signature.{u,v}} {M : Model.{u,v,w} L} {N : Model.{u,v,z} L} {V : Type i} {τ : V → L.S}
    (κ : Cardinal.{k}), ℵ₀ ≤ κ → Saturated N κ →
  HasCardinalLT V κ → ∀ (a : Assignment M τ) (b : Assignment N τ), Agree a b →
    ∀ (s : L.S) (x : M.D s), ∃ y : N.D s, Agree (push M a x) (push N b y)

def back_type : Prop := ∀ {L : Signature.{u,v}} {M : Model.{u,v,w} L} {N : Model.{u,v,z} L} {V : Type i} {τ : V → L.S}
    (κ : Cardinal.{k}), ℵ₀ ≤ κ → Saturated M κ →
  HasCardinalLT V κ → ∀ (a : Assignment M τ) (b : Assignment N τ), Agree a b →
    ∀ (s : L.S) (y : N.D s), ∃ x : M.D s, Agree (push M a x) (push N b y)
end Specs.JointFoundations.FND03.Sorted
