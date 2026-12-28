import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND01.TupleLists
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND01.ConstructorInitial

namespace JointFoundations.FND01.ListAlgebra
open Constructor TupleLists
universe u v w z

abbrev Shape (A : Type u) (B : Type v) := Unit ⊕ (A × B)

def onMap (A : Type u) {B : Type v} {C : Type w} (f : B → C) :
    Shape A B → Shape A C
  | .inl x => .inl x
  | .inr p => .inr (p.1, f p.2)

def action (A : Type u) : Action.{v, max u v} where
  obj := Shape A
  map := onMap A
  map_id := by intro B; funext x; cases x <;> rfl
  map_comp := by intro B C D f g; funext x; cases x <;> rfl

def assemble {A : Type u} {B : Type v} (e : B) (h : A × B → B) : Shape A B → B :=
  Sum.elim (fun _ => e) h

def constructors (A : Type u) : Shape A (Tuple A) → Tuple A :=
  assemble nil (fun p => prepend p.1 p.2)

namespace Specs

def laws : Prop :=
  ∀ (A : Type u) (B : Type v) (C : Type w) (D : Type z) (f : B → C) (g : C → D),
    onMap A (id : B → B) = id ∧ onMap A (g ∘ f) = onMap A g ∘ onMap A f

def branches : Prop :=
  ∀ (A : Type u) (B : Type v),
    ∃ E : (Shape A B → B) ≃ (B × (A × B → B)),
      (∀ b, E b = (b (.inl ()), fun p => b (.inr p))) ∧
      (∀ e h, E.symm (e, h) = assemble e h)

def equations : Prop :=
  ∀ (A : Type u) (B : Type v) (e : B) (h : A × B → B) (f : Tuple A → B),
    Intertwines (onMap A) (constructors A) (assemble e h) f ↔
      f nil = e ∧ ∀ a t, f (prepend a t) = h (a, f t)

def universal : Prop :=
  ∀ (A : Type u) (B : Type v) (b : Shape A B → B),
    ∃! f : Tuple A → B, Intertwines (onMap A) (constructors A) b f

def initial : Prop :=
  ∀ (A : Type u), (action A).IsInitial (U := Tuple A) (constructors A)

def uniqueIso : Prop :=
  ∀ (A : Type u) (B C : Type v) (b : Shape A B → B) (c : Shape A C → C),
    (action A).IsInitial (U := B) b → (action A).IsInitial (U := C) c →
    ∃! E : B ≃ C, Intertwines (onMap A) b c E ∧ Intertwines (onMap A) c b E.symm

def emptyAlphabet : Prop :=
  ∀ (A : Type u) [IsEmpty A], (∀ t : Tuple A, t = nil) ∧
    ∀ (B : Type v) (e : B) (h : A × B → B) (f : Tuple A → B),
      Intertwines (onMap A) (constructors A) (assemble e h) f ↔ f nil = e

end Specs
end JointFoundations.FND01.ListAlgebra
