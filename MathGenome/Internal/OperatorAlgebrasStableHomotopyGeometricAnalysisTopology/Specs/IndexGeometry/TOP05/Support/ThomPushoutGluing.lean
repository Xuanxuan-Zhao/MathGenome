import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HPi
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs

open CategoryTheory JointTopology.Homotopy
open scoped unitInterval
namespace IndexGeometry.TOP05.ThomGluing

def HEP {A X : TopCat.{0}} (i : A ⟶ X) : Prop :=
  ∀ (Z : TopCat.{0}) (g : C(X,Z)) (h : C(A × I,Z)), (∀ a, h (a,0) = g (i a)) →
    ∃ H : C(X × I,Z), (∀ x, H (x,0) = g x) ∧ ∀ a t, H (i a,t) = h (a,t)

def statement : Prop :=
  ∀ {A X Y P A' X' Y' P' : TopCat.{0}}
    {i : A ⟶ X} {j : A ⟶ Y} {l : X ⟶ P} {r : Y ⟶ P}
    {i' : A' ⟶ X'} {j' : A' ⟶ Y'} {l' : X' ⟶ P'} {r' : Y' ⟶ P'},
    IsPushout i j l r → IsPushout i' j' l' r' →
    Topology.IsClosedEmbedding i → HEP i → Topology.IsClosedEmbedding i' → HEP i' →
    ∀ (a : A ⟶ A') (x : X ⟶ X') (y : Y ⟶ Y') (p : P ⟶ P'),
    i ≫ x = a ≫ i' → j ≫ y = a ≫ j' → l ≫ p = x ≫ l' → r ≫ p = y ≫ r' →
    HPi.Spec.weakEquivalence a.hom → HPi.Spec.weakEquivalence x.hom →
    HPi.Spec.weakEquivalence y.hom → HPi.Spec.weakEquivalence p.hom

end IndexGeometry.TOP05.ThomGluing
