import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Operads
import Mathlib.Order.Sigma.Lex

namespace JointFoundations.FND08

inductive ModuleColor where
  | a | m

namespace Ordered
universe w
variable {C : Type} {M : C → Prop} {first : Bool} {I J : Type w}

/-- A strict linear order. A marked input must be extreme, so there can
be at most one. The output is marked exactly when such an input exists. -/
structure Operation (M : C → Prop) (first : Bool) (x : I → C) (z : C) where
  lt : I → I → Prop
  irrefl : ∀ i, ¬ lt i i
  trans : ∀ {i j k}, lt i j → lt j k → lt i k
  tri : ∀ i j, lt i j ∨ i = j ∨ lt j i
  output : M z ↔ ∃ i, M (x i)
  extreme : ∀ {i j}, lt i j → ¬ M (x (if first then j else i))

variable {x : I → C} {z : C}

theorem Operation.ext (f g : Operation M first x z)
    (h : ∀ i j, f.lt i j → g.lt i j) : f = g := by
  have e : f.lt = g.lt := by
    funext i j
    apply propext
    refine ⟨h i j, fun u => ?_⟩
    rcases f.tri i j with v | rfl | v
    · exact v
    · exact (g.irrefl _ u).elim
    · exact (g.irrefl _ (g.trans u (h _ _ v))).elim
  cases f
  cases g
  cases e
  rfl

def pull (e : J ≃ I) (f : Operation M first x z) :
    Operation M first (x ∘ e) z where
  lt i j := f.lt (e i) (e j)
  irrefl _ := f.irrefl _
  trans := f.trans
  tri i j := (f.tri (e i) (e j)).imp_right (Or.imp_left (fun h => e.injective h))
  output := f.output.trans (e.surjective.exists (p := fun i => M (x i)))
  extreme := by
    intro i j h
    cases first <;> exact f.extreme h

def one (M : C → Prop) (first : Bool) (z : C) :
    Operation M first (fun _ : PUnit.{w+1} => z) z where
  lt _ _ := False
  irrefl _ := id
  trans h := h.elim
  tri _ _ := .inr (.inl rfl)
  output := ⟨fun h => ⟨.unit, h⟩, fun ⟨_, h⟩ => h⟩
  extreme h := h.elim

def concat {B : J → Type w} {y : J → C} {a : ∀ j, B j → C}
    (g : Operation M first y z) (f : ∀ j, Operation M first (a j) (y j)) :
    Operation M first (fun p : Sigma B => a p.1 p.2) z where
  lt := Sigma.Lex g.lt (fun j => (f j).lt)
  irrefl := by
    rintro _ (⟨_, _, h⟩ | ⟨_, _, h⟩)
    · exact g.irrefl _ h
    · exact (f _).irrefl _ h
  trans := by
    rintro _ _ _ (⟨_, _, h⟩ | ⟨_, _, h⟩) (⟨_, _, k⟩ | ⟨_, _, k⟩)
    · exact .left _ _ (g.trans h k)
    · exact .left _ _ h
    · exact .left _ _ k
    · exact .right _ _ ((f _).trans h k)
  tri := by
    rintro ⟨i, u⟩ ⟨j, v⟩
    rcases g.tri i j with h | rfl | h
    · exact .inl (.left _ _ h)
    · rcases (f i).tri u v with k | rfl | k
      · exact .inl (.right _ _ k)
      · exact .inr (.inl rfl)
      · exact .inr (.inr (.right _ _ k))
    · exact .inr (.inr (.left _ _ h))
  output := by
    rw [g.output]
    constructor
    · rintro ⟨j, h⟩
      obtain ⟨i, k⟩ := (f j).output.mp h
      exact ⟨⟨j, i⟩, k⟩
    · rintro ⟨⟨j, i⟩, h⟩
      exact ⟨j, (f j).output.mpr ⟨i, h⟩⟩
  extreme := by
    rintro _ _ (⟨u, v, h⟩ | ⟨u, v, h⟩) k
    · apply g.extreme h
      cases first
      · exact (f _).output.mpr ⟨u, k⟩
      · exact (f _).output.mpr ⟨v, k⟩
    · cases first <;> exact (f _).extreme h k

/-- Ordered operations with an optional distinguished end input. -/
def operad (M : C → Prop) (first : Bool) : ColoredOperad.{0,w,w} where
  Color := C
  Op := Operation M first
  reindex := fun e _ _ f => pull e f
  unit := one M first
  subst := concat
  reindex_refl := by intros; rfl
  reindex_trans := by intros; rfl
  reindex_subst := by
    intro J J' _ _ I I' _ _ e d y z x g f
    symm
    apply Operation.ext
    rintro _ _ (⟨_, _, h⟩ | ⟨_, _, h⟩)
    · exact Sigma.Lex.left _ _ h
    · exact Sigma.Lex.right _ _ h
  unit_subst := by
    intro I _ x z f
    apply Operation.ext
    rintro _ _ (⟨_, _, h⟩ | ⟨_, _, h⟩)
    · exact False.elim h
    · exact h
  subst_unit := by
    intro J _ y z g
    apply Operation.ext
    rintro _ _ (⟨_, _, h⟩ | ⟨_, _, h⟩)
    · exact h
    · exact False.elim h
  subst_assoc := by
    intro J _ I _ K _ z y x a g f h
    apply Operation.ext
    rintro _ _ (⟨u, v, l⟩ | ⟨u, v, l⟩)
    · cases l with
      | left _ _ t => exact Sigma.Lex.left _ _ t
      | right _ _ t => exact Sigma.Lex.right _ _ (Sigma.Lex.left _ _ t)
    · exact Sigma.Lex.right _ _ (Sigma.Lex.right _ _ l)

end Ordered
end JointFoundations.FND08

namespace Specs.JointFoundations.FND08
open _root_.JointFoundations.FND08

def orderedType.{w} := ColoredOperad.{0,w,w}
def assValue.{w} : orderedType.{w} := Ordered.operad (fun _ : Unit => False) false
def lmValue.{w} : orderedType.{w} := Ordered.operad (· = ModuleColor.m) false
def rmValue.{w} : orderedType.{w} := Ordered.operad (· = ModuleColor.m) true

open ModuleColor

def moduleProfileType.{w} : Prop :=
  ∀ {I : Type w} [Finite I] {x : I → ModuleColor} {first : Bool}
    (f : Ordered.Operation (· = m) first x m),
    (∃! i, x i = m) ∧ ∀ i j, x i = a → x j = m →
      if first then f.lt j i else f.lt i j

def algebraProfileType.{w} : Prop :=
  ∀ {I : Type w} [Finite I] {x : I → ModuleColor} {first : Bool},
    Ordered.Operation (· = m) first x a → ∀ i, x i = a

def emptyType.{w} : Prop :=
  ∀ (I : Type w) [Finite I] [IsEmpty I],
    Nonempty (Unique (assValue.Op (fun _ : I => ()) ()))

end Specs.JointFoundations.FND08
