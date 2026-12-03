import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Waldhausen.SConstruction
import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

noncomputable section

open CategoryTheory CategoryTheory.Limits
open KTheoryFoundations.Waldhausen
open KTheoryFoundations.Waldhausen.SConstructionSpec

universe u v u' v'

namespace KTheoryFoundations.Waldhausen.RelativeCofibrationSpec
set_option linter.checkUnivs false

local notation "Exact" => _root_.Specs.KTheoryFoundations.Waldhausen.isExact
local notation "Relative" => _root_.Specs.KTheoryFoundations.Waldhausen.isRelativeCofibration
local notation "ExactSequence" =>
  _root_.Specs.KTheoryFoundations.Waldhausen.isExactNaturalCofibrationSequence
local notation "ExactFunctor" => _root_.Specs.KTheoryFoundations.Waldhausen.exactFunctor

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
variable {W : WaldhausenStructure C} {n : ℕ}

/-- The naturality square comparing two horizontal arrows in quotient diagrams. -/
def horizontalSquare {A B : S W n} (f : A ⟶ B) {k i j : Fin (n + 1)}
    (h : k ≤ i) (l : i ≤ j) :
    CommSq (A.obj.map (across h l)) (f.hom.app (interval k i h))
      (f.hom.app (interval k j (h.trans l))) (B.obj.map (across h l)) :=
  ⟨f.hom.naturality (across h l)⟩

/-- The Waldhausen condition on the first row and its relative latching maps. -/
def cofibrations (W : WaldhausenStructure C) (n : ℕ) : MorphismProperty (S W n) :=
  fun _ _ f =>
    (∀ j, W.cofibrations (f.hom.app (row j))) ∧
    ∀ i j (h : i < j), Relative W (horizontalSquare f (Fin.zero_le i) h.le)

def IsRelativeStructure (W : WaldhausenStructure C) (n : ℕ)
    (V : WaldhausenStructure (S W n)) : Prop :=
  V.zero = zeroFlag W n ∧ V.cofibrations = cofibrations W n ∧ V.weakEquivalences = isWeak W

def eval (W : WaldhausenStructure C) (p : Ar n) : S W n ⥤ C where
  obj A := A.obj.obj p
  map f := f.hom.app p

def evalArrow (W : WaldhausenStructure C) {p q : Ar n} (f : p ⟶ q) :
    eval W p ⟶ eval W q where
  app A := A.obj.map f
  naturality _ _ g := (g.hom.naturality f).symm

abbrev source (W : WaldhausenStructure C) := eval W (row (1 : Fin 3))
abbrev middle (W : WaldhausenStructure C) := eval W (row (2 : Fin 3))
abbrev quotient (W : WaldhausenStructure C) := eval W (interval (1 : Fin 3) 2 (by decide))
abbrev inclusion (W : WaldhausenStructure C) : source W ⟶ middle W :=
  evalArrow W (homOfLE (by decide))
abbrev projection (W : WaldhausenStructure C) : middle W ⟶ quotient W :=
  evalArrow W (homOfLE (by decide))

def PointwisePushout {A B X P : S W n} (i : A ⟶ B) (f : A ⟶ X)
    (j : B ⟶ P) (k : X ⟶ P) : Prop :=
  ∀ p, IsPushout (i.hom.app p) (f.hom.app p) (j.hom.app p) (k.hom.app p)

def RelativeStructureExists : Prop :=
  ∀ {C : Type u} [Category.{v} C] (W : WaldhausenStructure C) (n : ℕ),
    ∃ V, IsRelativeStructure W n V

def PushoutIsPointwise : Prop :=
  ∀ {C : Type u} [Category.{v} C] (W : WaldhausenStructure C) (n : ℕ)
    {A B X P : S W n} {i : A ⟶ B} {f : A ⟶ X} {j : B ⟶ P} {k : X ⟶ P},
    cofibrations W n i → IsPushout i f j k → PointwisePushout i f j k

/-- Includes arbitrary quotient rows and the equality cases needed by degeneracies. -/
def RelativeOnSubquotients : Prop :=
  ∀ {C : Type u} [Category.{v} C] (W : WaldhausenStructure C) (n : ℕ)
    {A B : S W n} {f : A ⟶ B}, cofibrations W n f →
    (∀ p, W.cofibrations (f.hom.app p)) ∧
    ∀ k i j (h : k ≤ i) (l : i ≤ j), Relative W (horizontalSquare f h l)

def EvalExact : Prop :=
  ∀ {C : Type u} [Category.{v} C] (W : WaldhausenStructure C) (n : ℕ)
    (V : WaldhausenStructure (S W n)), IsRelativeStructure W n V →
    ∀ p, Exact V W (eval W p)

def RestrictExact : Prop :=
  ∀ {C : Type u} [Category.{v} C] (W : WaldhausenStructure C)
    {m n : SimplexCategory} (α : m ⟶ n)
    (V : WaldhausenStructure (S W n.len)) (U : WaldhausenStructure (S W m.len)),
    IsRelativeStructure W n.len V → IsRelativeStructure W m.len U →
    Exact V U (restrict W α)


def pointwiseFamily (W : WaldhausenStructure C) (n : ℕ)
    (V : WaldhausenStructure (Fin n → C)) : Prop :=
  V.zero = (fun _ => W.zero) ∧
  (∀ (X Y : Fin n → C) (f : X ⟶ Y), V.cofibrations f ↔ ∀ t, W.cofibrations (f t)) ∧
  (∀ (X Y : Fin n → C) (f : X ⟶ Y), V.weakEquivalences f ↔ ∀ t, W.weakEquivalences (f t))

abbrev summands {n : ℕ} (p : Ar n) :=
  {t : Fin n // p.val.1.val ≤ t.val ∧ t.val < p.val.2.val}

/-- The interval entries are the indicated coproducts, and the diagram maps
retain precisely the summands surviving the increase of the lower endpoint. -/
structure SplitFlagData (W : WaldhausenStructure C) (n : ℕ) (F : (Fin n → C) ⥤ S W n) where
  ι : ∀ (X : Fin n → C) (p : Ar n) (t : summands p), X t.val ⟶ ((F ⋙ eval W p).obj X)
  isColimit : ∀ X p, IsColimit (Cofan.mk ((F ⋙ eval W p).obj X) (ι X p))
  naturality : ∀ {X Y : Fin n → C} (f : X ⟶ Y) p (t : summands p),
    ι X p t ≫ (F ⋙ eval W p).map f = f t.val ≫ ι Y p t
  retains : ∀ X {p q : Ar n} (f : p ⟶ q) (t : summands p) (ht : q.val.1.val ≤ t.val.val),
    ι X p t ≫ (F.obj X).obj.map f =
      ι X q ⟨t.val, ht, lt_of_lt_of_le t.property.2 (leOfHom f).2⟩
  kills : ∀ X {p q : Ar n} (f : p ⟶ q) (t : summands p) (_ : t.val.val < q.val.1.val),
    ι X p t ≫ (F.obj X).obj.map f = W.zeroIsZero.from_ _ ≫ W.zeroIsZero.to_ _

def FamilyStructureExists : Prop :=
  ∀ {C : Type u} [Category.{v} C] (W : WaldhausenStructure C) (n : ℕ),
    ∃ V, pointwiseFamily W n V

def SplitFlagExact : Prop :=
  ∀ {C : Type u} [Category.{v} C] (W : WaldhausenStructure C) (n : ℕ)
    (V : WaldhausenStructure (Fin n → C)) (U : WaldhausenStructure (S W n)),
    pointwiseFamily W n V → IsRelativeStructure W n U →
    ∃ F : (Fin n → C) ⥤ S W n, Exact V U F ∧ Nonempty (SplitFlagData W n F)

def RealizesSequence (V : WaldhausenStructure D) {F₁ F₂ F₃ : C ⥤ D}
    (i : F₁ ⟶ F₂) (q : F₂ ⟶ F₃) (H : C ⥤ S V 2) : Prop :=
  ∃ (e₁ : F₁ ≅ H ⋙ source V) (e₂ : F₂ ≅ H ⋙ middle V) (e₃ : F₃ ≅ H ⋙ quotient V),
    i ≫ e₂.hom = e₁.hom ≫ Functor.whiskerLeft H (inclusion V) ∧
    q ≫ e₃.hom = e₂.hom ≫ Functor.whiskerLeft H (projection V)

def ExactSequenceIff : Prop :=
  ∀ {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    (W : WaldhausenStructure C) (V : WaldhausenStructure D)
    (U : WaldhausenStructure (S V 2)), IsRelativeStructure V 2 U →
    ∀ {F₁ F₂ F₃ : ExactFunctor W V} (i : F₁.val ⟶ F₂.val) (q : F₂.val ⟶ F₃.val),
    ExactSequence W V i q ↔ ∃ H : C ⥤ S V 2, RealizesSequence V i q H ∧ Exact W U H

def ExactFunctorSequence : Prop :=
  ∀ {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    (W : WaldhausenStructure C) (V : WaldhausenStructure D)
    (U : WaldhausenStructure (S V 2)), IsRelativeStructure V 2 U →
    ∀ (H : C ⥤ S V 2), Exact W U H →
    ∃ (F₁ F₂ F₃ : ExactFunctor W V) (i : F₁.val ⟶ F₂.val) (q : F₂.val ⟶ F₃.val),
      ExactSequence W V i q ∧ RealizesSequence V i q H

def cofibrationsType := type_of% (@cofibrations)
def evalType := type_of% (@eval)
def evalArrowType := type_of% (@evalArrow)

end KTheoryFoundations.Waldhausen.RelativeCofibrationSpec
