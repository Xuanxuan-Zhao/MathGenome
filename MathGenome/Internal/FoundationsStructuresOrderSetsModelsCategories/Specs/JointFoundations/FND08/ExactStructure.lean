import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Additive
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs

open CategoryTheory CategoryTheory.Limits

namespace Specs.JointFoundations.FND08

universe v u
attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

def PairClassType := ∀ (C : Type u) [Category.{v} C], Type (max u v)

abbrev PairClass (C : Type u) [Category.{v} C] :=
  ∀ ⦃X Y Z : C⦄, (X ⟶ Y) → (Y ⟶ Z) → Prop

def IsPairIsoType :=
  ∀ {C : Type u} [Category.{v} C] {X Y Z X' Y' Z' : C},
    (X ⟶ Y) → (Y ⟶ Z) → (X' ⟶ Y') → (Y' ⟶ Z') → Prop

/-- The two squares must use the same middle isomorphism. -/
def IsPairIso {C : Type u} [Category.{v} C] {X Y Z X' Y' Z' : C}
    (i : X ⟶ Y) (p : Y ⟶ Z) (j : X' ⟶ Y') (q : Y' ⟶ Z') : Prop :=
  ∃ (a : X ≅ X') (b : Y ≅ Y') (c : Z ≅ Z'),
    i ≫ b.hom = a.hom ≫ j ∧ p ≫ c.hom = b.hom ≫ q

def SplitPairType :=
  ∀ {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
    {X Y Z : C}, (X ⟶ Y) → (Y ⟶ Z) → Prop

/-- Require a displayed complementary summand even without idempotent completeness. -/
def SplitPair {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
    {X Y Z : C} (i : X ⟶ Y) (p : Y ⟶ Z) : Prop :=
  ∃ A B : C, IsPairIso i p (biprod.inl : A ⟶ A ⊞ B) (biprod.snd : A ⊞ B ⟶ B)

def FirstMapType :=
  ∀ {C : Type u} [Category.{v} C], PairClass C → ∀ {X Y : C}, (X ⟶ Y) → Prop

def FirstMap {C : Type u} [Category.{v} C] (E : PairClass C) {X Y : C} (i : X ⟶ Y) : Prop :=
  ∃ (Z : C) (p : Y ⟶ Z), E i p

def SecondMapType :=
  ∀ {C : Type u} [Category.{v} C], PairClass C → ∀ {Y Z : C}, (Y ⟶ Z) → Prop

def SecondMap {C : Type u} [Category.{v} C] (E : PairClass C) {Y Z : C} (p : Y ⟶ Z) : Prop :=
  ∃ (X : C) (i : X ⟶ Y), E i p

def IsExactStructureType :=
  ∀ {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C], PairClass C → Prop

/-- FND08-C04-03. Only the indicated spans and cospans must admit universal squares. -/
structure ExactAxioms {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
    (E : PairClass C) : Prop where
  shortExact : ∀ {X Y Z : C} {i : X ⟶ Y} {p : Y ⟶ Z}, E i p → ShortExactPair i p
  iso : ∀ {X Y Z X' Y' Z' : C} {i : X ⟶ Y} {p : Y ⟶ Z} {j : X' ⟶ Y'} {q : Y' ⟶ Z'},
    E i p → IsPairIso i p j q → E j q
  split : ∀ {X Y Z : C} {i : X ⟶ Y} {p : Y ⟶ Z}, SplitPair i p → E i p
  first_comp : ∀ {X Y Z : C} {i : X ⟶ Y} {j : Y ⟶ Z},
    FirstMap E i → FirstMap E j → FirstMap E (i ≫ j)
  second_comp : ∀ {X Y Z : C} {p : X ⟶ Y} {q : Y ⟶ Z},
    SecondMap E p → SecondMap E q → SecondMap E (p ≫ q)
  pushout : ∀ {X Y X' : C} {i : X ⟶ Y}, FirstMap E i → ∀ f : X ⟶ X',
    HasPushout i f ∧ ∀ {Y' : C} {g : Y ⟶ Y'} {j : X' ⟶ Y'}, IsPushout i f g j → FirstMap E j
  pullback : ∀ {Y Z Z' : C} {p : Y ⟶ Z}, SecondMap E p → ∀ f : Z' ⟶ Z,
    HasPullback p f ∧ ∀ {Y' : C} {g : Y' ⟶ Y} {q : Y' ⟶ Z'}, IsPullback g q p f → SecondMap E q

abbrev IsExactStructure {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
    (E : PairClass C) : Prop := ExactAxioms E

def QuillenExactStructureType :=
  ∀ (C : Type u) [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C], Type (max u v)

abbrev QuillenExactStructure (C : Type u) [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C] :=
  { E : PairClass C // IsExactStructure E }

end Specs.JointFoundations.FND08
