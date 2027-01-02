import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.Evidence
import Mathlib.CategoryTheory.EqToHom

/-! FND-04 C05, interpretation in a chosen cartesian closed category. -/
namespace PC2D1.FND04.ChosenCCC
open CategoryTheory PC2D1.FND04.Evidence
universe u v w v' w'

/-- The arguments of exp are the domain A followed by the codomain B. -/
structure Data (C : Type w) [Category.{v} C] where
  one : C
  bang (X : C) : X ⟶ one
  unique {X : C} (f : X ⟶ one) : f = bang X
  prod : C → C → C
  p (A B : C) : prod A B ⟶ A
  q (A B : C) : prod A B ⟶ B
  pair {X A B : C} : (X ⟶ A) → (X ⟶ B) → (X ⟶ prod A B)
  pair_p {X A B : C} (f : X ⟶ A) (g : X ⟶ B) : pair f g ≫ p A B = f
  pair_q {X A B : C} (f : X ⟶ A) (g : X ⟶ B) : pair f g ≫ q A B = g
  pair_eta {X A B : C} (h : X ⟶ prod A B) : pair (h ≫ p A B) (h ≫ q A B) = h
  exp : C → C → C
  ev (A B : C) : prod (exp A B) A ⟶ B
  curry {X A B : C} : (prod X A ⟶ B) → (X ⟶ exp A B)
  uncurry_curry {X A B : C} (k : prod X A ⟶ B) :
    pair (p X A ≫ curry k) (q X A) ≫ ev A B = k
  curry_uncurry {X A B : C} (g : X ⟶ exp A B) :
    curry (pair (p X A ≫ g) (q X A) ≫ ev A B) = g

variable {C : Type w} [Category.{v} C] {D : Type w'} [Category.{v'} D]

/-- On-the-nose preservation. The transports use only the object equalities. -/
structure Strict (S : Data C) (T : Data D) (F : C ⥤ D) : Prop where
  one : F.obj S.one = T.one
  prod (A B : C) : F.obj (S.prod A B) = T.prod (F.obj A) (F.obj B)
  exp (A B : C) : F.obj (S.exp A B) = T.exp (F.obj A) (F.obj B)
  p (A B : C) : F.map (S.p A B) = eqToHom (prod A B) ≫ T.p (F.obj A) (F.obj B)
  q (A B : C) : F.map (S.q A B) = eqToHom (prod A B) ≫ T.q (F.obj A) (F.obj B)
  ev (A B : C) : F.map (S.ev A B) =
    eqToHom ((prod (S.exp A B) A).trans
      (congrArg (fun X => T.prod X (F.obj A)) (exp A B))) ≫ T.ev (F.obj A) (F.obj B)

namespace Data
variable {Atom : Type u} (S : Data C) (ρ : Atom → C)

def ty : Ty Atom → C
  | .atom a => ρ a
  | .one => S.one
  | .prod A B => S.prod (ty A) (ty B)
  | .arr A B => S.exp (ty A) (ty B)

def contextList : List (Nat × Ty Atom) → C
  | [] => S.one
  | e :: l => S.prod (contextList l) (S.ty ρ e.2)

def context (Γ : Ctx Atom) : C := S.contextList ρ Γ.entries

open Classical in
noncomputable def lookup (x : Nat) (A : Ty Atom) :
    (l : List (Nat × Ty Atom)) → (x,A) ∈ l → (S.contextList ρ l ⟶ S.ty ρ A)
  | [], h => False.elim (List.not_mem_nil h)
  | e :: l, h =>
    if he : (x,A) = e then
      S.q (S.contextList ρ l) (S.ty ρ e.2) ≫
        eqToHom (congrArg (fun z => S.ty ρ z.2) he.symm)
    else
      S.p (S.contextList ρ l) (S.ty ρ e.2) ≫
        lookup x A l ((List.mem_cons.mp h).resolve_left he)

noncomputable def term {Γ : Ctx Atom} {A : Ty Atom} :
    Tm Γ A → (S.context ρ Γ ⟶ S.ty ρ A)
  | .var x h => S.lookup ρ x _ _ h
  | .star => S.bang _
  | .pair s t => S.pair (term s) (term t)
  | .fst t => term t ≫ S.p _ _
  | .snd t => term t ≫ S.q _ _
  | .lam _ _ _ t => S.curry (term t)
  | .app f a => S.pair (term f) (term a) ≫ S.ev _ _

def tuple {X : C} : (l : List (Nat × Ty Atom)) →
    (∀ x A, (x,A) ∈ l → (X ⟶ S.ty ρ A)) → (X ⟶ S.contextList ρ l)
  | [], _ => S.bang X
  | (x,A) :: l, f =>
    S.pair (tuple l (fun y B h => f y B (List.mem_cons_of_mem _ h)))
      (f x A List.mem_cons_self)

noncomputable def assignment {Δ Γ : Ctx Atom} (σ : Assignment Δ Γ) :
    S.context ρ Δ ⟶ S.context ρ Γ :=
  S.tuple ρ Γ.entries (fun x A h => S.term ρ (σ x A h))
end Data

namespace Expected
def DataType := (C : Type w) → [Category.{v} C] → Type (max v w)
def DataValue := @Data
def StrictType := {C : Type w} → [Category.{v} C] → {D : Type w'} → [Category.{v'} D] →
  Data C → Data D → (C ⥤ D) → Prop
def StrictValue := @Strict
def tyType := {C : Type w} → [Category.{v} C] → {Atom : Type u} →
  (S : Data C) → (ρ : Atom → C) → Ty Atom → C
def contextListType := {C : Type w} → [Category.{v} C] → {Atom : Type u} →
  (S : Data C) → (ρ : Atom → C) → List (Nat × Ty Atom) → C
def contextType := {C : Type w} → [Category.{v} C] → {Atom : Type u} →
  (S : Data C) → (ρ : Atom → C) → Ctx Atom → C
def lookupType := {C : Type w} → [Category.{v} C] → {Atom : Type u} →
  (S : Data C) → (ρ : Atom → C) → (x : Nat) → (A : Ty Atom) → (l : List (Nat × Ty Atom)) → (x,A) ∈ l → (S.contextList ρ l ⟶ S.ty ρ A)
def termType := {C : Type w} → [Category.{v} C] → {Atom : Type u} →
  (S : Data C) → (ρ : Atom → C) → {Γ : Ctx Atom} → {A : Ty Atom} → Tm Γ A → (S.context ρ Γ ⟶ S.ty ρ A)
def tupleType := {C : Type w} → [Category.{v} C] → {Atom : Type u} →
  (S : Data C) → (ρ : Atom → C) → {X : C} → (l : List (Nat × Ty Atom)) → (∀ x A, (x,A) ∈ l → (X ⟶ S.ty ρ A)) → (X ⟶ S.contextList ρ l)
def assignmentType := {C : Type w} → [Category.{v} C] → {Atom : Type u} →
  (S : Data C) → (ρ : Atom → C) → {Δ Γ : Ctx Atom} → Assignment Δ Γ → (S.context ρ Δ ⟶ S.context ρ Γ)
def tyValue := @Data.ty
def contextListValue := @Data.contextList
def contextValue := @Data.context
noncomputable def lookupValue := @Data.lookup
noncomputable def termValue := @Data.term
def tupleValue := @Data.tuple
noncomputable def assignmentValue := @Data.assignment
end Expected
end PC2D1.FND04.ChosenCCC
