import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaCupFoundation
import Mathlib.CategoryTheory.Products.Associator

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory GeoVolumeTwo.Etale
universe u
noncomputable section
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] HasDerivedCategory.standard GeoVolumeTwo.Etale.tensorW Sheaf.monoidalCategory Sheaf.symmetricCategory

namespace GeoVolumeTwo.Etale.Cup.Triple
section
variable {A B : Type*} [Category* A] [Category* B] (P : A × A ⥤ A)
abbrev left := (CategoryTheory.prod.associativity A A A).inverse ⋙ P.prod (𝟭 A) ⋙ P
abbrev right := (𝟭 A).prod P ⋙ P
abbrev three (F : A ⥤ B) := F.prod (F.prod F)
variable {P} {U : B × B ⥤ B} {F : A ⥤ B} (e : F.prod F ⋙ U ≅ P ⋙ F)

def cmpL : three F ⋙ left U ≅ left P ⋙ F :=
  Functor.isoWhiskerLeft (CategoryTheory.prod.associativity A A A).inverse
    (Functor.isoWhiskerRight (NatIso.prod e (Iso.refl F)) U ≪≫
      Functor.isoWhiskerLeft (P.prod (𝟭 A)) e)

def cmpR : three F ⋙ right U ≅ right P ⋙ F :=
  Functor.isoWhiskerRight (NatIso.prod (Iso.refl F) e) U ≪≫
    Functor.isoWhiskerLeft ((𝟭 A).prod P) e
end

variable (C : Type*) [Category* C] [Abelian C] [MonoidalCategory C]
  [MonoidalPreadditive C] [HasCoproducts.{0} C]
  [∀ M : C, PreservesColimitsOfSize.{0,0} (tensorLeft M)]
  [∀ M : C, PreservesColimitsOfSize.{0,0} (tensorRight M)]

abbrev allTensor := Functor.uncurry.obj (curriedTensor C).map₂CochainComplex
open Classes DerivedCategory.Plus
def Law {A : Type*} [Category* A] (P : A × A ⥤ A) (X : ℤ → A)
    (δ : ∀ i j, X (i+j) ⟶ P.obj (X i,X j)) (a : left P ≅ right P) : Prop :=
  ∀ i j k, δ (i+j) k ≫ P.map (X := (X (i+j),X k)) (Y := (P.obj (X i,X j),X k))
      (δ i j,𝟙 _) ≫ a.hom.app (X i,X j,X k) =
    eqToHom (congrArg X (add_assoc i j k)) ≫ δ i (j+k) ≫
      P.map (X := (X i,X (j+k))) (Y := (X i,P.obj (X j,X k))) (𝟙 _,δ j k)

def Global (T : Descent C) (d : left T.derived ≅ right T.derived) : Prop :=
  ∀ (R : Type u) [Field R] (S : Descent (ModuleCat.{u} R))
    {L : DerivedCategory.Plus (ModuleCat.{u} R) ⥤ DerivedCategory.Plus C}
    {G : DerivedCategory.Plus C ⥤ DerivedCategory.Plus (ModuleCat.{u} R)}
    (b : L ⊣ G) (e : L.prod L ⋙ T.derived ≅ S.derived ⋙ L)
    (s : ∀ i, gen C i ≅ L.obj (generator R i)),
    Compatible T R S e s →
    let t := pair b e b.counit b.counit
    (∀ (i j : ℤ) (K M : DerivedCategory.Plus C)
      (f : generator R i ⟶ G.obj K) (g : generator R j ⟶ G.obj M),
      transpose R b s (cupHom R S t i j f g) =
        multiply T (transpose R b s f) (transpose R b s g)) →
    ∀ (i j k : ℤ) (K M N : DerivedCategory.Plus C)
      (f : generator R i ⟶ G.obj K) (g : generator R j ⟶ G.obj M) (h : generator R k ⟶ G.obj N),
      ((H R (i+j+k)).map (G.map (d.hom.app (K,M,N)))).hom
        (evalPlus R (i+j+k) (cupHom R S t (i+j) k (cupHom R S t i j f g) h)) =
      recast R (add_assoc i j k) (K := G.obj ((right T.derived).obj (K,M,N)))
        (evalPlus R (i+(j+k)) (cupHom R S t i (j+k) f (cupHom R S t j k g h)))

def Result (T : Descent C) : Prop :=
  ∃ (a : left T.bounded ≅ right T.bounded) (d : left T.derived ≅ right T.derived),
    (∀ X Y Z : CochainComplex.Plus C,
      (cmpL (U := allTensor C) T.total.symm).hom.app (X,Y,Z) ≫
        (a.hom.app (X,Y,Z)).hom =
      (HomologicalComplex.associator X.obj Y.obj Z.obj).hom ≫
        (cmpR (U := allTensor C) T.total.symm).hom.app (X,Y,Z)) ∧
    (∀ X Y Z : CochainComplex.Plus C,
      (cmpL T.comparison).hom.app (X,Y,Z) ≫ Q.map (a.hom.app (X,Y,Z)) =
      d.hom.app (Q.obj X,Q.obj Y,Q.obj Z) ≫ (cmpR T.comparison).hom.app (X,Y,Z)) ∧
    Law T.derived (gen C) (delta C T) d ∧
    (∀ (i j k : ℤ) (K M N : DerivedCategory.Plus C)
      (f : gen C i ⟶ K) (g : gen C j ⟶ M) (h : gen C k ⟶ N),
      multiply T (multiply T f g) h ≫ d.hom.app (K,M,N) =
        eqToHom (congrArg (gen C) (add_assoc i j k)) ≫ multiply T f (multiply T g h)) ∧
    Global.{u} C T d
end GeoVolumeTwo.Etale.Cup.Triple

namespace Specs.GeoVolumeTwo.EtaCupAssoc
open _root_.GeoVolumeTwo.Etale.Cup
def derivedAssoc : Prop := ∀ (C : Type*) [Category* C] [Abelian C] [MonoidalCategory C]
  [MonoidalPreadditive C] [HasCoproducts.{0} C]
  [∀ M : C, PreservesColimitsOfSize.{0,0} (tensorLeft M)]
  [∀ M : C, PreservesColimitsOfSize.{0,0} (tensorRight M)]
  (T : Descent C), Triple.Result.{u} C T

def sheafColimits : Prop := ∀ (X : Scheme.{u}) (R : Type u) [Field R] [Finite R]
    (M : ModSheaf X R), PreservesColimitsOfSize.{0,0} (tensorLeft M) ∧
      PreservesColimitsOfSize.{0,0} (tensorRight M)
end Specs.GeoVolumeTwo.EtaCupAssoc
