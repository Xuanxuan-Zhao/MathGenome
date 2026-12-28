import Mathlib.CategoryTheory.FiberedCategory.Fibered
import Mathlib.CategoryTheory.FiberedCategory.Fiber
import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
import Mathlib.CategoryTheory.Sites.Descent.DescentDataPrime

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits Opposite
open CategoryTheory.Bicategory
namespace Specs.JointFoundations.FND08.Fibered
noncomputable section
universe t v w u z
variable {C : Type u} [Category.{v} C] {E : Type z} [Category.{w} E] (p : E ⥤ C)

abbrev CartesianLift {A B : C} (f : A ⟶ B) {x y : E} (a : x ⟶ y) :=
  IsStronglyCartesian p f a

def CartesianLiftType := ∀ {C : Type u} [Category.{v} C] {E : Type z} [Category.{w} E]
  (p : E ⥤ C) {A B : C} (f : A ⟶ B) {x y : E} (_ : x ⟶ y), Prop

def Choices := ∀ {C : Type u} [Category.{v} C] {E : Type z} [Category.{w} E]
  (p : E ⥤ C) {A B : C} (f : A ⟶ B) {x y : p.Fiber A} {b : E}
  (a : x.1 ⟶ b) (d : y.1 ⟶ b), CartesianLift p f a → CartesianLift p f d →
    ∃! e : x ≅ y, e.hom.1 ≫ d = a

/-- A functorial choice of lifts along one arrow. -/
structure Lifts {A B : C} (f : A ⟶ B) where
  F : p.Fiber B ⥤ p.Fiber A
  π (x : p.Fiber B) : (F.obj x).1 ⟶ x.1
  cart (x) : CartesianLift p f (π x)
  natural {x y} (a : x ⟶ y) : (F.map a).1 ≫ π y = π x ≫ a.1

def NaturalChoices := ∀ {C : Type u} [Category.{v} C] {E : Type z} [Category.{w} E]
  {p : E ⥤ C} {A B : C} {f : A ⟶ B} (L K : Lifts p f),
    ∃! e : L.F ≅ K.F, ∀ x, (e.hom.app x).1 ≫ K.π x = L.π x

structure System where
  L {A B : C} (f : A ⟶ B) : Lifts p f
  unit (A : C) : (L (𝟙 A)).F ≅ 𝟭 _
  mul {A B D : C} (f : A ⟶ B) (g : B ⟶ D) :
    (L (f ≫ g)).F ≅ (L g).F ⋙ (L f).F
  unit_fac (A : C) (x : p.Fiber A) : ((unit A).hom.app x).1 = (L (𝟙 A)).π x
  mul_fac {A B D : C} (f : A ⟶ B) (g : B ⟶ D) (x : p.Fiber D) :
    ((mul f g).hom.app x).1 ≫ (L f).π ((L g).F.obj x) ≫ (L g).π x =
      (L (f ≫ g)).π x

def Existence := ∀ {C : Type u} [Category.{v} C] {E : Type z} [Category.{w} E]
  (p : E ⥤ C), (∀ (x : E) (A : C) (f : A ⟶ p.obj x),
    ∃ (y : E) (a : y ⟶ x), CartesianLift p f a) → Nonempty (System p)

variable {p} (R : System p)
abbrev base (p : E ⥤ C) (X : Cᵒᵖ) := Cat.of (p.Fiber X.unop)
abbrev action {X Y : Cᵒᵖ} (f : X ⟶ Y) : base p X ⟶ base p Y :=
  (R.L f.unop).F.toCatHom
abbrev one (X : Cᵒᵖ) : action R (𝟙 X) ≅ 𝟙 _ := Cat.Hom.isoMk (R.unit X.unop)
abbrev two {X Y Z : Cᵒᵖ} (f : X ⟶ Y) (g : Y ⟶ Z) :
    action R (f ≫ g) ≅ action R f ≫ action R g := Cat.Hom.isoMk (R.mul g.unop f.unop)

structure Coherent : Prop where
  assoc {W X Y Z : Cᵒᵖ} (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z) :
    (two R (f ≫ g) h).hom ≫ (two R f g).hom ▷ action R h ≫
      (α_ (action R f) (action R g) (action R h)).hom ≫
      action R f ◁ (two R g h).inv ≫ (two R f (g ≫ h)).inv = eqToHom (by simp)
  left {X Y : Cᵒᵖ} (f : X ⟶ Y) :
    (two R (𝟙 X) f).hom ≫ (one R X).hom ▷ action R f ≫
      (λ_ (action R f)).hom = eqToHom (by simp)
  right {X Y : Cᵒᵖ} (f : X ⟶ Y) :
    (two R f (𝟙 Y)).hom ≫ action R f ◁ (one R Y).hom ≫
      (ρ_ (action R f)).hom = eqToHom (by simp)

def Coherence := ∀ {C : Type u} [Category.{v} C] {E : Type z} [Category.{w} E]
  {p : E ⥤ C} (R : System p), Coherent R

abbrev indexed (h : Coherent R) : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{w,z} :=
  LocallyDiscrete.mkPseudofunctor (base p) (action R) (one R) (two R)
    h.assoc h.left h.right

variable (h : Coherent R) {ι : Type t} {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S}
  (sq : ∀ i j, ChosenPullback (f i) (f j))
  (tr : ∀ i j k, ChosenPullback₃ (sq i j) (sq j k) (sq i k))

abbrev Data := (indexed R h).DescentData' sq tr

def restriction : p.Fiber S ⥤ Data R h sq tr :=
  (indexed R h).toDescentData f ⋙
    Pseudofunctor.DescentData'.fromDescentDataFunctor (indexed R h) sq tr

def DataType := ∀ {C : Type u} [Category.{v} C] {E : Type z} [Category.{w} E]
  {p : E ⥤ C} (R : System p) (_ : Coherent R) {ι : Type t} {S : C} {X : ι → C}
  {f : ∀ i, X i ⟶ S} (sq : ∀ i j, ChosenPullback (f i) (f j))
  (_ : ∀ i j k, ChosenPullback₃ (sq i j) (sq j k) (sq i k)), Type (max t z w)

def restrictionType := ∀ {C : Type u} [Category.{v} C] {E : Type z} [Category.{w} E]
  {p : E ⥤ C} (R : System p) (h : Coherent R) {ι : Type t} {S : C} {X : ι → C}
  {f : ∀ i, X i ⟶ S} (sq : ∀ i j, ChosenPullback (f i) (f j))
  (tr : ∀ i j k, ChosenPullback₃ (sq i j) (sq j k) (sq i k)),
    p.Fiber S ⥤ Data R h sq tr

end
end Specs.JointFoundations.FND08.Fibered
