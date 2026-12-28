import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.OrderedOperads
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.D04_01
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Logic.Equiv.Sum
import Mathlib.Basic.Finite.Sum

noncomputable section
open CategoryTheory MonoidalCategory
open JointFoundations.FND08
namespace Specs.JointFoundations.FND08.AssAlg
open D04
universe w u v

abbrev U := PUnit.{w+1}
abbrev E := PEmpty.{w+1}
abbrev O (I : Type w) := Ordered.Operation (fun _ : Unit => False) false (fun _ : I => ()) ()
def single : O U := Ordered.one _ _ ()
def zero : O E where
  lt _ _ := False
  irrefl _ := id
  trans h := h.elim
  tri i := nomatch i
  output := by simp
  extreme h := h.elim

def append {I J : Type w} (o : O I) (p : O J) : O (I ⊕ J) where
  lt := Sum.Lex o.lt p.lt
  irrefl := by rintro (i|j) h <;> cases h <;> first | apply o.irrefl _ ‹_› | apply p.irrefl _ ‹_›
  trans := by rintro _ _ _ h k; cases h <;> cases k <;> constructor <;> first | exact o.trans ‹_› ‹_› | exact p.trans ‹_› ‹_›
  tri := by
    rintro (i|i) (j|j)
    · rcases o.tri i j with h|rfl|h
      · exact .inl (.inl h)
      · exact .inr (.inl rfl)
      · exact .inr (.inr (.inl h))
    · exact .inl (.sep _ _)
    · exact .inr (.inr (.sep _ _))
    · rcases p.tri i j with h|rfl|h
      · exact .inl (.inr h)
      · exact .inr (.inl rfl)
      · exact .inr (.inr (.inr h))
  output := by simp
  extreme _ := id

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  (T : Tensors.{w,u,v} C) {I J K : Type w} [Finite I] [Finite J] [Finite K]
abbrev pow (A : C) (I : Type w) [Finite I] := T.obj (fun _ : I => A)
abbrev Op (A : C) (I : Type w) [Finite I] := pow T A I ⟶ A
def perm (A : C) (e : I ≃ J) : pow T A I ≅ pow T A J := T.perm e (fun _ => A)
def tensorMap {A B : C} (f : A ⟶ B) (I : Type w) [Finite I] : pow T A I ⟶ pow T B I :=
  T.map (X := fun _ => A) (Y := fun _ => B) (fun _ => f)
def empty (A : C) : pow T A E ≅ 𝟙_ C := T.empty _
def blocks {A : C} {D : I → Type w} [∀ i, Finite (D i)] (f : ∀ i, Op T A (D i)) :
    pow T A (Sigma D) ⟶ pow T A I :=
  (T.split (I := D) (fun _ _ => A)).hom ≫
    T.map (X := fun i => pow T A (D i)) (Y := fun _ => A) f

/-- Structural comparisons for disjoint unions. The upstream operadic
coherence diagrams alone do not specify how T relates to the given ⊗. -/
structure Cuts where
  cut : ∀ (A : C) (I J : Type w) [Finite I] [Finite J],
    pow T A (I ⊕ J) ≅ pow T A I ⊗ pow T A J
  permute : ∀ (A : C) {I J L M : Type w} [Finite I] [Finite J] [Finite L] [Finite M]
    (e : I ≃ L) (d : J ≃ M),
    (perm T A (Equiv.sumCongr e d)).hom ≫ (cut A L M).hom =
    (cut A I J).hom ≫ ((perm T A e).hom ⊗ₘ (perm T A d).hom)
  natural : ∀ {A B : C} (f : A ⟶ B) (I J : Type w) [Finite I] [Finite J],
    tensorMap T f (I ⊕ J) ≫ (cut B I J).hom =
    (cut A I J).hom ≫ (tensorMap T f I ⊗ₘ tensorMap T f J)
  emptyNat : ∀ {A B : C} (f : A ⟶ B), tensorMap T f E ≫ (empty T B).hom = (empty T A).hom
  left : ∀ (A : C) (I : Type w) [Finite I],
    (cut A E I).hom ≫ ((empty T A).hom ⊗ₘ 𝟙 _) ≫ (λ_ _).hom =
    (perm T A (Equiv.emptySum E I)).hom
  right : ∀ (A : C) (I : Type w) [Finite I],
    (cut A I E).hom ≫ (𝟙 _ ⊗ₘ (empty T A).hom) ≫ (ρ_ _).hom =
    (perm T A (Equiv.sumEmpty I E)).hom
  assoc : ∀ (A : C) (I J K : Type w) [Finite I] [Finite J] [Finite K],
    (cut A (I ⊕ J) K).hom ≫ ((cut A I J).hom ⊗ₘ 𝟙 _) ≫ (α_ _ _ _).hom =
    (perm T A (Equiv.sumAssoc I J K)).hom ≫ (cut A I (J ⊕ K)).hom ≫ (𝟙 _ ⊗ₘ (cut A J K).hom)
  distribute : ∀ {A : C} {I J : Type w} [Finite I] [Finite J]
    {D : I ⊕ J → Type w} [∀ i, Finite (D i)] (f : ∀ i, Op T A (D i)),
    blocks T f ≫ (cut A I J).hom =
    (perm T A (Equiv.sumSigmaDistrib D)).hom ≫
      (cut A (Σ i, D (.inl i)) (Σ j, D (.inr j))).hom ≫
      (blocks T (D := fun i => D (.inl i)) (fun i => f (.inl i)) ⊗ₘ
       blocks T (D := fun j => D (.inr j)) (fun j => f (.inr j)))
  nullary : ∀ {A : C} {D : E → Type w} [∀ i, Finite (D i)] (f : ∀ i, Op T A (D i)),
    blocks T f = (perm T A (Equiv.equivOfIsEmpty _ _)).hom

abbrev Act (A : C) := Action T assValue (fun _ => A)
def value {A : C} (a : Act T A) {I : Type w} [Finite I] (o : O I) : Op T A I :=
  a.map (x := fun _ => ()) (z := ()) o
def binary (H : Cuts T) (A : C) : pow T A (U.{w} ⊕ U.{w}) ≅ A ⊗ A :=
  H.cut A U U ≪≫ (T.one A ⊗ᵢ T.one A)
def Preserves {A B : C} (a : Act T A) (b : Act T B) (f : A ⟶ B) :=
  ∀ {I : Type w} [Finite I] (o : O I), value T a o ≫ f = tensorMap T f I ≫ value T b o

def Classification : Prop :=
  ∀ (C : Type u) [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
    (T : Tensors.{w,u,v} C), Coherent T → ∀ H : Cuts T,
    ∃ F : ∀ A : C, Act T A ≃ MonObj A,
      (∀ (A : C) (a : Act T A),
        (F A a).one = (empty T A).inv ≫ value T a zero ∧
        (F A a).mul = (binary T H A).inv ≫ value T a (append single single)) ∧
      ∀ {A B : C} (a : Act T A) (b : Act T B) (f : A ⟶ B),
        Preserves T a b f ↔ ((F A a).one ≫ f = (F B b).one ∧
          (F A a).mul ≫ f = (f ⊗ₘ f) ≫ (F B b).mul)

/-- Existence for every given symmetric tensor, with no choice of comparisons
required of the caller. -/
def Specialization : Prop :=
  ∀ (C : Type u) [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C],
    ∃ T : Tensors.{w,u,v} C, Coherent T ∧ ∃ H : Cuts T,
    ∃ F : ∀ A : C, Act T A ≃ MonObj A,
      (∀ (A : C) (a : Act T A),
        (F A a).one = (empty T A).inv ≫ value T a zero ∧
        (F A a).mul = (binary T H A).inv ≫ value T a (append single single)) ∧
      ∀ {A B : C} (a : Act T A) (b : Act T B) (f : A ⟶ B),
        Preserves T a b f ↔ ((F A a).one ≫ f = (F B b).one ∧
          (F A a).mul ≫ f = (f ⊗ₘ f) ≫ (F B b).mul)
end Specs.JointFoundations.FND08.AssAlg
