import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaCupFoundation
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory GeoVolumeTwo.Etale
open GeoVolumeTwo.Etale.Cup GeoVolumeTwo.Etale.Cup.Classes DerivedCategory.Plus Category
universe u
noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] HasDerivedCategory.standard GeoVolumeTwo.Etale.tensorW
  Sheaf.monoidalCategory Sheaf.symmetricCategory

namespace GeoVolumeTwo.Etale.Cup.Units
abbrev left {A : Type*} [Category* A] (X : A) := ((Functor.const A).obj X).prod' (𝟭 A)
abbrev right {A : Type*} [Category* A] (X : A) := (𝟭 A).prod' ((Functor.const A).obj X)
end GeoVolumeTwo.Etale.Cup.Units
open GeoVolumeTwo.Etale.Cup.Units
namespace Specs.GeoVolumeTwo.EtaCupUnit

def sheafPreservation : Prop := ∀ (X : Scheme.{u}) (R : Type u) [Field R] [Finite R],
    let D := ModSheaf X R
    (∀ Y, PreservesColimit (Functor.empty.{0} D) ((curriedTensor D).obj Y)) ∧
    (∀ Y, PreservesColimit (Functor.empty.{0} D) ((curriedTensor D).flip.obj Y))

def unitLaws : Prop := ∀ {D : Type*} [Category* D] [Abelian D] [MonoidalCategory D]
    [MonoidalPreadditive D] [HasCoproducts.{0} D]
    [∀ X, PreservesColimit (Functor.empty.{0} D) ((curriedTensor D).obj X)]
    [∀ X, PreservesColimit (Functor.empty.{0} D) ((curriedTensor D).flip.obj X)]
    (T : Descent D),
  ∃ (l : left (gen D 0) ⋙ T.derived ≅ 𝟭 _)
    (r : right (gen D 0) ⋙ T.derived ≅ 𝟭 _),
  (∀ X : CochainComplex.Plus D,
    let U := singlePlus (𝟙_ D) 0
    l.inv.app (Q.obj X) = Q.map (X := X) (Y := T.bounded.obj (U,X))
      (ObjectProperty.homMk ((HomologicalComplex.leftUnitor X.obj).inv ≫
        T.total.inv.app (U,X))) ≫ T.comparison.inv.app (U,X)) ∧
  (∀ (i : ℤ) (K : DerivedCategory.Plus D) (f : gen D i ⟶ K),
    multiply T (𝟙 (gen D 0)) f ≫ l.hom.app K =
      eqToHom (congrArg (gen D) (zero_add i)) ≫ f) ∧
  (∀ X : CochainComplex.Plus D,
    let U := singlePlus (𝟙_ D) 0
    r.inv.app (Q.obj X) = Q.map (X := X) (Y := T.bounded.obj (X,U))
      (ObjectProperty.homMk ((HomologicalComplex.rightUnitor X.obj).inv ≫
        T.total.inv.app (X,U))) ≫ T.comparison.inv.app (X,U)) ∧
  (∀ (i : ℤ) (K : DerivedCategory.Plus D) (f : gen D i ⟶ K),
    multiply T f (𝟙 (gen D 0)) ≫ r.hom.app K =
      eqToHom (congrArg (gen D) (add_zero i)) ≫ f) ∧

  ∀ (R : Type u) [Field R] (S : Descent (ModuleCat.{u} R))
    {L : DerivedCategory.Plus (ModuleCat.{u} R) ⥤ DerivedCategory.Plus D}
    {G : DerivedCategory.Plus D ⥤ DerivedCategory.Plus (ModuleCat.{u} R)}
    (b : L ⊣ G) (e : L.prod L ⋙ T.derived ≅ S.derived ⋙ L)
    (s : ∀ i, gen D i ≅ L.obj (generator R i)),
    Compatible T R S e s →
    (∀ (i j : ℤ) (K M : DerivedCategory.Plus D)
      (f : generator R i ⟶ G.obj K) (g : generator R j ⟶ G.obj M),
      transpose R b s (cupHom R S (pair b e b.counit b.counit) i j f g) =
        multiply T (transpose R b s f) (transpose R b s g)) →
    ∃ w : generator R 0 ⟶ G.obj (gen D 0), transpose R b s w = 𝟙 _ ∧
    ∀ (i : ℤ) (K : DerivedCategory.Plus D) (f : generator R i ⟶ G.obj K),
      ((H R (0+i)).map (G.map (l.hom.app K))).hom
        (evalPlus R (0+i) (cupHom R S (pair b e b.counit b.counit) 0 i w f)) =
        recast R (zero_add i) (K := G.obj K) (evalPlus R i f) ∧
      ((H R (i+0)).map (G.map (r.hom.app K))).hom
        (evalPlus R (i+0) (cupHom R S (pair b e b.counit b.counit) i 0 f w)) =
        recast R (add_zero i) (K := G.obj K) (evalPlus R i f)
end Specs.GeoVolumeTwo.EtaCupUnit
