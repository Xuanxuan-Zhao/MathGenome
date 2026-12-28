import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Topoi
import Mathlib.CategoryTheory.EquivalenceRelation
import Mathlib.CategoryTheory.Limits.Shapes.DisjointCoproduct
import Mathlib.CategoryTheory.Limits.VanKampen

open CategoryTheory CategoryTheory.Limits

namespace Specs.JointFoundations.FND08

/-- Both conditions take a category as argument. As for IsGrothendieckTopos,
w in the values fixes the universe of small sets. For homs presented in
that universe use v = w. -/
def GiraudConditionType.{v,u} := ∀ (E : Type u) [Category.{v} E], Prop

/-- FND08-D03-04 (ii). The left adjoint reflects presheaves into E. -/
def GiraudReflective.{w,v,u} (E : Type u) [Category.{v} E] : Prop :=
  ∃ (C : Type w) (_ : SmallCategory C) (i : E ⥤ (Cᵒᵖ ⥤ Type w))
    (a : (Cᵒᵖ ⥤ Type w) ⥤ E),
    i.Full ∧ i.Faithful ∧ Nonempty (a ⊣ i) ∧ PreservesFiniteLimits a

/-- FND08-D03-04 (iii). Joint monicity in IsEquivalenceRelation expresses
monicity into the binary product. Its witnesses include the diagonal,
interchange and composition on the pullback of composable pairs.
IsUniversalColimit tests pullbacks along every map into the cocone point
and supplies the colimit itself by base change along the identity. -/
def GiraudIntrinsic.{w,v,u} (E : Type u) [Category.{v} E] : Prop :=
  HasFiniteLimits E ∧
  HasCoproducts.{w} E ∧
  (∀ (I : Type w) (X : I → E), CoproductDisjoint X ∧
    ∀ (c : Cofan X), IsColimit c → IsUniversalColimit c) ∧
  (∀ (R X : E) (p₁ p₂ : R ⟶ X), IsEquivalenceRelation p₁ p₂ →
    ∃ (q : Cofork p₁ p₂), IsKernelPair q.π p₁ p₂ ∧ IsUniversalColimit q) ∧
  (∃ (I : Type w) (G : I → E), ∀ (X Y : E) (f g : X ⟶ Y),
    (∀ (i : I) (h : G i ⟶ X), h ≫ f = h ≫ g) → f = g)

end Specs.JointFoundations.FND08
