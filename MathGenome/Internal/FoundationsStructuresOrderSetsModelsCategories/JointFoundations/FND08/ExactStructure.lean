import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.Additive
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.ExactStructure

open CategoryTheory CategoryTheory.Limits

namespace JointFoundations.FND08

universe v u
attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

abbrev PairClass (C : Type u) [Category.{v} C] :=
  ∀ ⦃X Y Z : C⦄, (X ⟶ Y) → (Y ⟶ Z) → Prop

/-- The two squares must use the same middle isomorphism. -/
def IsPairIso {C : Type u} [Category.{v} C] {X Y Z X' Y' Z' : C}
    (i : X ⟶ Y) (p : Y ⟶ Z) (j : X' ⟶ Y') (q : Y' ⟶ Z') : Prop :=
  ∃ (a : X ≅ X') (b : Y ≅ Y') (c : Z ≅ Z'),
    i ≫ b.hom = a.hom ≫ j ∧ p ≫ c.hom = b.hom ≫ q

/-- Require a displayed complementary summand even without idempotent completeness. -/
def SplitPair {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
    {X Y Z : C} (i : X ⟶ Y) (p : Y ⟶ Z) : Prop :=
  ∃ A B : C, IsPairIso i p (biprod.inl : A ⟶ A ⊞ B) (biprod.snd : A ⊞ B ⟶ B)

def FirstMap {C : Type u} [Category.{v} C] (E : PairClass C) {X Y : C} (i : X ⟶ Y) : Prop :=
  ∃ (Z : C) (p : Y ⟶ Z), E i p

def SecondMap {C : Type u} [Category.{v} C] (E : PairClass C) {Y Z : C} (p : Y ⟶ Z) : Prop :=
  ∃ (X : C) (i : X ⟶ Y), E i p

abbrev IsExactStructure {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
    (E : PairClass C) : Prop := Specs.JointFoundations.FND08.ExactAxioms E

abbrev QuillenExactStructure (C : Type u) [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C] :=
  { E : PairClass C // IsExactStructure E }

end JointFoundations.FND08
