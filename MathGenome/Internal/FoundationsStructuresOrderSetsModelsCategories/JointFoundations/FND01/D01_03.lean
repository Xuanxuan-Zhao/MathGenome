import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND01.D01_03
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND01.TupleLists
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND01.ConstructorInitial

namespace JointFoundations.FND01.ListAlgebra
open Constructor TupleLists
universe u v w z

theorem laws :
  ∀ (A : Type u) (B : Type v) (C : Type w) (D : Type z) (f : B → C) (g : C → D),
    onMap A (id : B → B) = id ∧ onMap A (g ∘ f) = onMap A g ∘ onMap A f := by
  intro A B C D f g
  constructor <;> funext x <;> cases x <;> rfl

theorem branches :
  ∀ (A : Type u) (B : Type v),
    ∃ E : (Shape A B → B) ≃ (B × (A × B → B)),
      (∀ b, E b = (b (.inl ()), fun p => b (.inr p))) ∧
      (∀ e h, E.symm (e, h) = assemble e h) := by
  intro A B
  let E : (Shape A B → B) ≃ (B × (A × B → B)) :=
    { toFun := fun b => (b (.inl ()), fun p => b (.inr p))
      invFun := fun p => assemble p.1 p.2
      left_inv := by intro b; funext x; cases x <;> rfl
      right_inv := by intro p; rfl }
  exact ⟨E, fun _ => rfl, fun _ _ => rfl⟩

theorem equations :
  ∀ (A : Type u) (B : Type v) (e : B) (h : A × B → B) (f : Tuple A → B),
    Intertwines (onMap A) (constructors A) (assemble e h) f ↔
      f nil = e ∧ ∀ a t, f (prepend a t) = h (a, f t) := by
  intro A B e h f
  constructor
  · intro hf
    exact ⟨congrFun hf (.inl ()), fun a t => congrFun hf (.inr (a, t))⟩
  · rintro ⟨base, step⟩
    funext x
    cases x with
    | inl _ => exact base
    | inr p => exact step p.1 p.2

theorem universal :
  ∀ (A : Type u) (B : Type v) (b : Shape A B → B),
    ∃! f : Tuple A → B, Intertwines (onMap A) (constructors A) b f := by
  intro A B b
  let e := b (.inl ())
  let h : A × B → B := fun p => b (.inr p)
  have hb : b = assemble e h := by funext x; cases x <;> rfl
  rw [hb]
  obtain ⟨f, hf, uniq⟩ := TupleLists.recursion A B e h
  exact ⟨f, (equations A B e h f).mpr hf,
    fun g hg => uniq g ((equations A B e h g).mp hg)⟩

theorem initial :
  ∀ (A : Type u), (action A).IsInitial (U := Tuple A) (constructors A) := by
  intro A
  exact universal A

theorem uniqueIso :
  ∀ (A : Type u) (B C : Type v) (b : Shape A B → B) (c : Shape A C → C),
    (action A).IsInitial (U := B) b → (action A).IsInitial (U := C) c →
    ∃! E : B ≃ C, Intertwines (onMap A) b c E ∧ Intertwines (onMap A) c b E.symm := by
  intro A B C b c hb hc
  exact Constructor.initialEquiv (action A) (U := B) (V := C) b c hb hc

theorem emptyAlphabet :
  ∀ (A : Type u) [IsEmpty A], (∀ t : Tuple A, t = nil) ∧
    ∀ (B : Type v) (e : B) (h : A × B → B) (f : Tuple A → B),
      Intertwines (onMap A) (constructors A) (assemble e h) f ↔ f nil = e := by
  intro A inst
  constructor
  · intro t
    rcases TupleLists.decomposition A |>.2 t with ht | ⟨p, _⟩
    · exact ht
    · exact isEmptyElim p.1
  · intro B e h f
    rw [equations]
    exact ⟨And.left, fun hf => ⟨hf, fun a => isEmptyElim a⟩⟩

end JointFoundations.FND01.ListAlgebra
