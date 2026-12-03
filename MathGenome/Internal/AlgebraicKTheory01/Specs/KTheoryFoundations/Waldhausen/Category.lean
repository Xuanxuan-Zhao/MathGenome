import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
import Mathlib.CategoryTheory.MorphismProperty.Composition

/-!
# Waldhausen categories and exactness

The category and its chosen zero object are explicit. In particular, a functor
preserves the zero object if the image of the chosen zero is a zero object.
-/

open CategoryTheory CategoryTheory.Limits

universe v u v' u'

namespace KTheoryFoundations.Waldhausen

/-- Waldhausen structure on an existing category. The two morphism properties
give wide subcategories by closure under identities and composition. -/
structure WaldhausenStructure (C : Type u) [Category.{v} C] where
  zero : C
  zeroIsZero : IsZero zero
  cofibrations : MorphismProperty C
  weakEquivalences : MorphismProperty C
  cofibrations_comp : cofibrations.IsStableUnderComposition
  weakEquivalences_comp : weakEquivalences.IsStableUnderComposition
  isomorphisms_le_cofibrations : MorphismProperty.isomorphisms C ≤ cofibrations
  isomorphisms_le_weakEquivalences : MorphismProperty.isomorphisms C ≤ weakEquivalences
  cofibration_from_zero : ∀ (X : C) (f : zero ⟶ X), cofibrations f
  hasPushout {A B X : C} (i : A ⟶ B) (f : A ⟶ X) :
    cofibrations i → HasPushout i f
  cofibration_of_isPushout {A B X P : C} {i : A ⟶ B} {f : A ⟶ X}
    {j : B ⟶ P} {k : X ⟶ P} :
    IsPushout i f j k → cofibrations i → cofibrations k
  /-- A weak equivalence of spans along cofibrations gives a weak equivalence
  of their pushouts. -/
  gluing {A B X P A' B' X' P' : C}
    {i : A ⟶ B} {f : A ⟶ X} {j : B ⟶ P} {k : X ⟶ P}
    {i' : A' ⟶ B'} {f' : A' ⟶ X'} {j' : B' ⟶ P'} {k' : X' ⟶ P'}
    (h : IsPushout i f j k) (h' : IsPushout i' f' j' k')
    (a : A ⟶ A') (b : B ⟶ B') (x : X ⟶ X')
    (hb : i ≫ b = a ≫ i') (hx : f ≫ x = a ≫ f')
    (_ : cofibrations i) (_ : cofibrations i')
    (_ : weakEquivalences a) (_ : weakEquivalences b) (_ : weakEquivalences x) :
    weakEquivalences (h.desc (b ≫ j') (x ≫ k') (by
      simpa only [← Category.assoc, hb, hx] using congrArg (fun t => a ≫ t) h'.w))

variable {C : Type u} [Category.{v} C]

instance (W : WaldhausenStructure C) : W.cofibrations.IsMultiplicative where
  id_mem _ := W.isomorphisms_le_cofibrations _ (MorphismProperty.isomorphisms.infer_property _)
  comp_mem := W.cofibrations_comp.comp_mem

instance (W : WaldhausenStructure C) : W.weakEquivalences.IsMultiplicative where
  id_mem _ := W.isomorphisms_le_weakEquivalences _ (MorphismProperty.isomorphisms.infer_property _)
  comp_mem := W.weakEquivalences_comp.comp_mem

end KTheoryFoundations.Waldhausen

namespace Specs.KTheoryFoundations.Waldhausen

open _root_.KTheoryFoundations.Waldhausen (WaldhausenStructure)

-- The interface types are themselves polymorphic sort-valued definitions.
set_option linter.checkUnivs false

def WaldhausenCategoryType := ∀ (C : Type u) [Category.{v} C], Type (max u v)

def waldhausenCategory : WaldhausenCategoryType := fun C _ => WaldhausenStructure C

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]

def IsExactType :=
  ∀ {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D],
    WaldhausenStructure C → WaldhausenStructure D → (C ⥤ D) → Prop

def isExact (W : WaldhausenStructure C) (V : WaldhausenStructure D) (F : C ⥤ D) : Prop :=
  IsZero (F.obj W.zero) ∧
    (∀ ⦃A B : C⦄ (i : A ⟶ B), W.cofibrations i → V.cofibrations (F.map i)) ∧
    (∀ ⦃A B : C⦄ (f : A ⟶ B), W.weakEquivalences f → V.weakEquivalences (F.map f)) ∧
    (∀ ⦃A B X P : C⦄ ⦃i : A ⟶ B⦄ ⦃f : A ⟶ X⦄ ⦃j : B ⟶ P⦄ ⦃k : X ⟶ P⦄,
      W.cofibrations i → IsPushout i f j k →
        IsPushout (F.map i) (F.map f) (F.map j) (F.map k))

def ExactFunctorType :=
  ∀ {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D],
    WaldhausenStructure C → WaldhausenStructure D → Type (max u v u' v')

def exactFunctor (W : WaldhausenStructure C) (V : WaldhausenStructure D) :=
  {F : C ⥤ D // isExact W V F}

def IsCofibrationSequenceType :=
  ∀ {C : Type u} [Category.{v} C], WaldhausenStructure C →
    ∀ ⦃A B Q : C⦄, (A ⟶ B) → (B ⟶ Q) → Prop

def isCofibrationSequence (W : WaldhausenStructure C) ⦃A B Q : C⦄
    (i : A ⟶ B) (q : B ⟶ Q) : Prop :=
  W.cofibrations i ∧ IsPushout i (W.zeroIsZero.from_ A) q (W.zeroIsZero.to_ Q)

def CofibrationSequenceExists :=
  ∀ {C : Type u} [Category.{v} C] (W : WaldhausenStructure C)
    {A B : C} {i : A ⟶ B}, W.cofibrations i →
    ∃ (Q : C) (q : B ⟶ Q), isCofibrationSequence W i q

def IsRelativeCofibrationType :=
  ∀ {C : Type u} [Category.{v} C], WaldhausenStructure C →
    ∀ ⦃A B A' B' : C⦄ ⦃i : A ⟶ B⦄ ⦃a : A ⟶ A'⦄ ⦃b : B ⟶ B'⦄ ⦃i' : A' ⟶ B'⦄,
      CommSq i a b i' → Prop

def isRelativeCofibration (W : WaldhausenStructure C)
    ⦃A B A' B' : C⦄ ⦃i : A ⟶ B⦄ ⦃a : A ⟶ A'⦄ ⦃b : B ⟶ B'⦄ ⦃i' : A' ⟶ B'⦄
    (sq : CommSq i a b i') : Prop :=
  ∃ (P : C) (j : B ⟶ P) (k : A' ⟶ P) (h : IsPushout i a j k),
    W.cofibrations (h.desc b i' sq.w)

def RelativeCofibrationIff :=
  ∀ {C : Type u} [Category.{v} C] (W : WaldhausenStructure C)
    {A B A' B' P : C} {i : A ⟶ B} {a : A ⟶ A'} {b : B ⟶ B'} {i' : A' ⟶ B'}
    (sq : CommSq i a b i') {j : B ⟶ P} {k : A' ⟶ P} (h : IsPushout i a j k),
    isRelativeCofibration W sq ↔ W.cofibrations (h.desc b i' sq.w)

def IsExactNaturalCofibrationSequenceType :=
  ∀ {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    (W : WaldhausenStructure C) (V : WaldhausenStructure D)
    ⦃F' F F'' : exactFunctor W V⦄,
    (F'.val ⟶ F.val) → (F.val ⟶ F''.val) → Prop

def isExactNaturalCofibrationSequence (W : WaldhausenStructure C) (V : WaldhausenStructure D)
    ⦃F' F F'' : exactFunctor W V⦄ (ι : F'.val ⟶ F.val) (π : F.val ⟶ F''.val) : Prop :=
  (∀ X, isCofibrationSequence V (ι.app X) (π.app X)) ∧
    ∀ ⦃X Y : C⦄ (f : X ⟶ Y), W.cofibrations f →
      isRelativeCofibration V
        (⟨(ι.naturality f).symm⟩ :
          CommSq (ι.app X) (F'.val.map f) (F.val.map f) (ι.app Y))

end Specs.KTheoryFoundations.Waldhausen
