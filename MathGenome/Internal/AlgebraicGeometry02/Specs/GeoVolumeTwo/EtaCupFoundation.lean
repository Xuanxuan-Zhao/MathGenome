import Mathlib.CategoryTheory.Adjunction.Whiskering
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaDerived
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaStalk
import Mathlib.CategoryTheory.Sites.Point.IsMonoidalW
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.CategoryTheory.Monoidal.Closed.Braided
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.Functor.Currying
import Mathlib.Algebra.Homology.Monoidal

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory GeoVolumeTwo.Etale
universe u
noncomputable section
set_option maxHeartbeats 800000
local instance GeoVolumeTwo.Etale.tensorW (X : Scheme.{u}) (R : Type u) [CommRing R] :
    (X.smallEtaleTopology.W (A := ModuleCat.{u} R)).IsMonoidal :=
  (Scheme.isConservativeFamilyOfPoints_pointSmallEtale' X).isMonoidal_W _
attribute [local instance] Sheaf.monoidalCategory Sheaf.symmetricCategory

namespace Specs.GeoVolumeTwo.EtaCup

def stalkTensor : Prop := ∀ (X : Scheme.{u}) (R : Type u) [Field R] [Finite R]
    (Ω : Type u) [Field Ω] [IsSepClosed Ω] (s : Point X Ω),
    Nonempty ((Functor.prod (stalkMod s R) (stalkMod s R)) ⋙ tensor (ModuleCat.{u} R) ≅
      tensor (ModSheaf X R) ⋙ stalkMod s R)

def tensorExact : Prop := ∀ (X : Scheme.{u}) (R : Type u) [Field R] [Finite R]
    (M : ModSheaf X R),
    PreservesFiniteLimits (tensorLeft M) ∧ PreservesFiniteColimits (tensorLeft M) ∧
    PreservesFiniteLimits (tensorRight M) ∧ PreservesFiniteColimits (tensorRight M)

end Specs.GeoVolumeTwo.EtaCup

namespace GeoVolumeTwo.Etale.Cup
open HomologicalComplex

variable (C : Type*) [Category* C] [Abelian C] [MonoidalCategory C]
    [MonoidalPreadditive C] [HasCoproducts.{0} C]

abbrev totalTensor :=
  (CochainComplex.Plus.ι C).prod (CochainComplex.Plus.ι C) ⋙
    Functor.uncurry.obj (curriedTensor C).map₂CochainComplex

end GeoVolumeTwo.Etale.Cup

namespace Specs.GeoVolumeTwo.EtaCup
open GeoVolumeTwo.Etale.Cup

def tensorAdditive : Prop := ∀ (X : Scheme.{u}) (R : Type u) [Field R] [Finite R],
    MonoidalPreadditive (ModSheaf X R)

def totalBound : Prop := ∀ {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C]
    [MonoidalPreadditive C] [HasCoproducts.{0} C]
    (K L : CochainComplex.Plus C) (m n : ℤ),
    K.obj.IsStrictlyGE m → L.obj.IsStrictlyGE n →
      ((totalTensor C).obj (K, L)).IsStrictlyGE (m + n)

end Specs.GeoVolumeTwo.EtaCup

namespace GeoVolumeTwo.Etale.Cup
open Functor.OplaxMonoidal

section
variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D]
    {F : C ⥤ D} {G : D ⥤ C} [F.Monoidal] (a : F ⊣ G)
    {U : A ⥤ C} {V : B ⥤ C} {P : A ⥤ D} {T : B ⥤ D}
    (p : U ⋙ F ⟶ P) (q : V ⋙ F ⟶ T)

/-- Apply the tensor comparison followed by the two counits, then transpose. -/
def exterior (X : A) (Y : B) :
    U.obj X ⊗ V.obj Y ⟶ G.obj (P.obj X ⊗ T.obj Y) :=
  a.homEquiv _ _ (δ F _ _ ≫ (p.app X ⊗ₘ q.app Y))

def product (X Y : D) : G.obj X ⊗ G.obj Y ⟶ G.obj (X ⊗ Y) :=
  exterior a a.counit a.counit X Y

def unitMap : 𝟙_ C ⟶ G.obj (𝟙_ D) := a.homEquiv _ _ (η F)
end

def pulledCounit {A C D : Type*} [Category* A] [Category* C] [Category* D]
    {L : C ⥤ A} {U : A ⥤ C} {F : C ⥤ D} {P : A ⥤ D}
    (a : L ⊣ U) (e : F ≅ L ⋙ P) : U ⋙ F ⟶ P :=
  Functor.whiskerLeft U e.hom ≫ (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight a.counit P ≫ (Functor.leftUnitor P).hom

end GeoVolumeTwo.Etale.Cup

namespace Specs.GeoVolumeTwo.EtaCup
open _root_.GeoVolumeTwo.Etale.Cup

def exteriorNatural : Prop := ∀ {A B C D : Type*}
    [Category* A] [Category* B] [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D]
    {F : C ⥤ D} {G : D ⥤ C} [F.Monoidal] (a : F ⊣ G)
    {U : A ⥤ C} {V : B ⥤ C} {P : A ⥤ D} {T : B ⥤ D}
    (p : U ⋙ F ⟶ P) (q : V ⋙ F ⟶ T)
    {X X' : A} {Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y'),
    (U.map f ⊗ₘ V.map g) ≫ exterior a p q X' Y' =
      exterior a p q X Y ≫ G.map (P.map f ⊗ₘ T.map g)

def productLaws : Prop := ∀ {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D]
    {F : C ⥤ D} {G : D ⥤ C} [F.Monoidal] (a : F ⊣ G),
    (∀ X Y Z : D,
      product a X Y ▷ G.obj Z ≫ product a (X ⊗ Y) Z ≫ G.map (α_ X Y Z).hom =
      (α_ (G.obj X) (G.obj Y) (G.obj Z)).hom ≫ G.obj X ◁ product a Y Z ≫ product a X (Y ⊗ Z)) ∧
    (∀ X : D, (λ_ (G.obj X)).hom =
      unitMap a ▷ G.obj X ≫ product a (𝟙_ D) X ≫ G.map (λ_ X).hom) ∧
    (∀ X : D, (ρ_ (G.obj X)).hom =
      G.obj X ◁ unitMap a ≫ product a X (𝟙_ D) ≫ G.map (ρ_ X).hom)

def productSymmetry : Prop := ∀ {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D] [BraidedCategory C] [BraidedCategory D]
    {F : C ⥤ D} {G : D ⥤ C} [F.Braided] (a : F ⊣ G) (X Y : D),
    (β_ (G.obj X) (G.obj Y)).hom ≫ product a Y X =
      product a X Y ≫ G.map (β_ X Y).hom

end Specs.GeoVolumeTwo.EtaCup

namespace GeoVolumeTwo.Etale.Cup
attribute [local instance] HasDerivedCategory.standard

/-- Both the bounded total complex and its descent, with the two comparison isomorphisms. -/
structure Descent (C : Type*) [Category* C] [Abelian C] [MonoidalCategory C]
    [MonoidalPreadditive C] [HasCoproducts.{0} C] where
  bounded : CochainComplex.Plus C × CochainComplex.Plus C ⥤ CochainComplex.Plus C
  total : bounded ⋙ CochainComplex.Plus.ι C ≅ totalTensor C
  derived : DerivedCategory.Plus C × DerivedCategory.Plus C ⥤ DerivedCategory.Plus C
  comparison : (DerivedCategory.Plus.Q.prod DerivedCategory.Plus.Q) ⋙ derived ≅
    bounded ⋙ DerivedCategory.Plus.Q

end GeoVolumeTwo.Etale.Cup

namespace Specs.GeoVolumeTwo.EtaCup
open _root_.GeoVolumeTwo.Etale.Cup

def vectorDescent : Prop := ∀ (R : Type u) [Field R] [Finite R],
  Nonempty (Descent (ModuleCat.{u} R))

def sheafDescent : Prop := ∀ (X : Scheme.{u}) (R : Type u) [Field R] [Finite R],
  ∃ _ : MonoidalPreadditive (ModSheaf X R), ∃ _ : HasCoproducts.{0} (ModSheaf X R),
    Nonempty (Descent (ModSheaf X R))

end Specs.GeoVolumeTwo.EtaCup

namespace Specs.GeoVolumeTwo.EtaCup
open _root_.GeoVolumeTwo.Etale.Cup DerivedCategory.Plus
attribute [local instance] HasDerivedCategory.standard

/-- Functoriality under a cocontinuous additive strong monoidal functor
whose action on complexes induces the indicated derived functor. -/
def tensorComparison : Prop := ∀ {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalPreadditive C] [MonoidalPreadditive D]
    [HasCoproducts.{0} C] [HasCoproducts.{0} D]
    (F : C ⥤ D) [F.Additive] [F.Monoidal] [PreservesColimitsOfSize.{0,0} F]
    (T : Descent C) (U : Descent D) (G : DerivedCategory.Plus C ⥤ DerivedCategory.Plus D),
    (Q ⋙ G ≅ F.mapCochainComplexPlus ⋙ Q) →
      Nonempty (G.prod G ⋙ U.derived ≅ T.derived ⋙ G)

end Specs.GeoVolumeTwo.EtaCup

namespace Specs.GeoVolumeTwo.EtaCup
open HomologicalComplex

def signedSwap : Prop := ∀ {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C]
    [MonoidalPreadditive C] [HasCoproducts.{0} C] [BraidedCategory C]
    (K L : CochainComplex C ℤ),
    ∃ e : K.tensorObj L ≅ L.tensorObj K, ∀ (i j n : ℤ) (h : i + j = n),
      ιTensorObj K L i j n h ≫ e.hom.f n =
        (i * j).negOnePow • ((β_ (K.X i) (L.X j)).hom ≫
          ιTensorObj L K j i n (by omega))

end Specs.GeoVolumeTwo.EtaCup

namespace GeoVolumeTwo.Etale.Cup

/-- Transposition of a pair of natural maps, using only the comparison for the
two tensor bifunctors. In the exterior case the maps are pulled-back counits. -/
def pair {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
    {F : C ⥤ D} {G : D ⥤ C} (a : F ⊣ G)
    {S : C × C ⥤ C} {T : D × D ⥤ D} (e : F.prod F ⋙ T ≅ S ⋙ F)
    {U : A ⥤ C} {V : B ⥤ C} {P : A ⥤ D} {Z : B ⥤ D}
    (p : U ⋙ F ⟶ P) (q : V ⋙ F ⟶ Z) :
    U.prod V ⋙ S ⟶ P.prod Z ⋙ T ⋙ G :=
  (a.whiskerRight (A × B)).homEquiv (U.prod V ⋙ S) (P.prod Z ⋙ T)
    (Functor.whiskerLeft (U.prod V) e.inv ≫ Functor.whiskerRight (NatTrans.prod p q) T)

end GeoVolumeTwo.Etale.Cup

namespace Specs.GeoVolumeTwo.EtaCup
open _root_.GeoVolumeTwo.Etale.Cup _root_.GeoVolumeTwo.Etale.Derived
attribute [local instance] HasDerivedCategory.standard

def globalPair : Prop := ∀ (X : Scheme.{u}) (R : Type u) [Field R] [Finite R]
    [EnoughInjectives (ModuleCat.{u} R)] [∀ Y : Scheme.{u}, EnoughInjectives (ModSheaf Y R)]
    [MonoidalPreadditive (ModSheaf X R)] [HasCoproducts.{0} (ModSheaf X R)]
    (S : Descent (ModuleCat.{u} R)) (T : Descent (ModSheaf X R)),
    ∃ (_ : (constantMod X R).Additive)
      (a : constantMod X R ⊣ sections (ModuleCat.{u} R) X)
      (b : derive (constantMod X R) ⊣ RGamma (ModuleCat.{u} R) X),
      compatible a b ∧
      ∃ e : (derive (constantMod X R)).prod (derive (constantMod X R)) ⋙ T.derived ≅
          S.derived ⋙ derive (constantMod X R),
      ∀ K L : DerivedCategory.Plus (ModSheaf X R),
        let G := RGamma (ModuleCat.{u} R) X
        (pair b e b.counit b.counit).app (K,L) =
          b.homEquiv _ _ (e.inv.app (G.obj K,G.obj L) ≫
            T.derived.map (X := ((derive (constantMod X R)).obj (G.obj K),
              (derive (constantMod X R)).obj (G.obj L))) (Y := (K,L))
              (b.counit.app K,b.counit.app L))

end Specs.GeoVolumeTwo.EtaCup

namespace Specs.GeoVolumeTwo.EtaCup
open _root_.GeoVolumeTwo.Etale.Cup _root_.GeoVolumeTwo.Etale.Derived
attribute [local instance] HasDerivedCategory.standard

/-- The counit construction for any span of schemes. The geometric product
is obtained by taking the two projections. -/
def globalExterior : Prop := ∀ (X Y Z : Scheme.{u}) (p : Z ⟶ X) (q : Z ⟶ Y)
    (R : Type u) [Field R] [Finite R] [EnoughInjectives (ModuleCat.{u} R)]
    [∀ U : Scheme.{u}, EnoughInjectives (ModSheaf U R)]
    [MonoidalPreadditive (ModSheaf Z R)] [HasCoproducts.{0} (ModSheaf Z R)]
    (S : Descent (ModuleCat.{u} R)) (T : Descent (ModSheaf Z R))
    (c : continuousChange.{u}) (s : System (ModuleCat.{u} R) c)
    [(constantMod X R).Additive] [(constantMod Y R).Additive] [(constantMod Z R).Additive]
    (a : derive (constantMod X R) ⊣ RGamma (ModuleCat.{u} R) X)
    (b : derive (constantMod Y R) ⊣ RGamma (ModuleCat.{u} R) Y)
    (d : derive (constantMod Z R) ⊣ RGamma (ModuleCat.{u} R) Z)
    (e : (derive (constantMod Z R)).prod (derive (constantMod Z R)) ⋙ T.derived ≅
      S.derived ⋙ derive (constantMod Z R))
    (i : direct (ModuleCat.{u} R) c p ⋙ sections (ModuleCat.{u} R) X ≅ sections (ModuleCat.{u} R) Z)
    (j : direct (ModuleCat.{u} R) c q ⋙ sections (ModuleCat.{u} R) Y ≅ sections (ModuleCat.{u} R) Z),
    ∃ (_ : IsIso (comparison i)) (_ : IsIso (comparison j)),
    let l := (conjugateIsoEquiv (a.comp (s.derivedAdj p)) d).symm (asIso (comparison i)).symm
    let r := (conjugateIsoEquiv (b.comp (s.derivedAdj q)) d).symm (asIso (comparison j)).symm
    let U := RGamma (ModuleCat.{u} R) X
    let V := RGamma (ModuleCat.{u} R) Y
    ∃ t : U.prod V ⋙ S.derived ⟶ (s.pull p).prod (s.pull q) ⋙ T.derived ⋙ RGamma (ModuleCat.{u} R) Z,
    ∀ (K : DerivedCategory.Plus (ModSheaf X R)) (L : DerivedCategory.Plus (ModSheaf Y R)),
    t.app (K,L) = d.homEquiv _ _ (e.inv.app (U.obj K,V.obj L) ≫
      T.derived.map (X := ((derive (constantMod Z R)).obj (U.obj K),
        (derive (constantMod Z R)).obj (V.obj L))) (Y := ((s.pull p).obj K,(s.pull q).obj L))
        (l.hom.app (U.obj K) ≫ (s.pull p).map (a.counit.app K),
         r.hom.app (V.obj L) ≫ (s.pull q).map (b.counit.app L)))

end Specs.GeoVolumeTwo.EtaCup

namespace Specs.GeoVolumeTwo.EtaCup
open _root_.GeoVolumeTwo.Etale.Cup _root_.GeoVolumeTwo.Etale.Derived
attribute [local instance] HasDerivedCategory.standard

def pullTensor : Prop := ∀ (X Y : Scheme.{u}) (f : X ⟶ Y)
    (R : Type u) [Field R] [Finite R] [∀ U : Scheme.{u}, EnoughInjectives (ModSheaf U R)]
    (c : continuousChange.{u}) (s : System (ModuleCat.{u} R) c),
    Nonempty (inverseImage (ModuleCat.{u} R) f).Monoidal ∧
    ∀ [MonoidalPreadditive (ModSheaf X R)] [HasCoproducts.{0} (ModSheaf X R)]
      [MonoidalPreadditive (ModSheaf Y R)] [HasCoproducts.{0} (ModSheaf Y R)]
      (T : Descent (ModSheaf Y R)) (U : Descent (ModSheaf X R)),
      Nonempty ((s.pull f).prod (s.pull f) ⋙ U.derived ≅ T.derived ⋙ s.pull f)

end Specs.GeoVolumeTwo.EtaCup

namespace GeoVolumeTwo.Etale.Cup
open HomologicalComplex Category DerivedCategory
attribute [local instance] HasDerivedCategory.standard
section
variable {C : Type*} [Category* C] [Abelian C] (P : C) (i : ℤ)
local notation "S" => Functor.obj (CochainComplex.singleFunctor C i) P

def evaluate {K : DerivedCategory C} (f : Q.obj S ⟶ K) :
    P ⟶ (DerivedCategory.homologyFunctor C i).obj K :=
  (singleObjHomologySelfIso (.up ℤ) i P).inv ≫
    (homologyFunctorFactors C i).inv.app S ≫ (DerivedCategory.homologyFunctor C i).map f

end
end GeoVolumeTwo.Etale.Cup

namespace Specs.GeoVolumeTwo.EtaCup
open _root_.GeoVolumeTwo.Etale.Cup
attribute [local instance] HasDerivedCategory.standard

def projectiveEvaluation : Prop := ∀ {C : Type*} [Category* C] [Abelian C]
    (P : C) [Projective P] (i : ℤ) (K : DerivedCategory C),
    Function.Bijective (evaluate P i (K := K))

end Specs.GeoVolumeTwo.EtaCup

section
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] HasDerivedCategory.standard
namespace GeoVolumeTwo.Etale.Cup
open HomologicalComplex Category
variable (R : Type u) [Field R]

def singlePlus {C : Type*} [Category* C] [Abelian C] (P : C) (i : ℤ) :
    CochainComplex.Plus C :=
  ⟨(CochainComplex.singleFunctor C i).obj P, i, inferInstance⟩

def generator (i : ℤ) := DerivedCategory.Plus.Q.obj (singlePlus (𝟙_ (ModuleCat.{u} R)) i)

def evalPlus (i : ℤ) {K : DerivedCategory.Plus (ModuleCat.{u} R)} (f : generator R i ⟶ K) :
    (DerivedCategory.Plus.homologyFunctor (ModuleCat.{u} R) i).obj K :=
  (evaluate (𝟙_ (ModuleCat.{u} R)) i (K := K.obj) f.hom).hom (1 : R)

section
variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C]
    [MonoidalPreadditive C] [HasCoproducts.{0} C] (K L : CochainComplex C ℤ)
open mapBifunctor Preadditive
@[reassoc] lemma ι_diff (i j n : ℤ) (h : i + j = n) :
    ιTensorObj K L i j n h ≫ (tensorObj K L).d n (n+1) =
    ComplexShape.ε₁ (.up ℤ) (.up ℤ) (.up ℤ) (i,j) •
      (K.d i (i+1) ▷ L.X j ≫ ιTensorObj K L (i+1) j (n+1) (by omega)) +
    ComplexShape.ε₂ (.up ℤ) (.up ℤ) (.up ℤ) (i,j) •
      (K.X i ◁ L.d j (j+1) ≫ ιTensorObj K L i (j+1) (n+1) (by omega)) := by
  unfold ιTensorObj HomologicalComplex.tensorObj
  rw [d_eq, comp_add, ι_D₁, ι_D₂,
    d₁_eq _ _ _ _ (show (ComplexShape.up ℤ).Rel i (i+1) from rfl) _ _
      (show i+1+j = n+1 by omega),
    d₂_eq _ _ _ _ _ (show (ComplexShape.up ℤ).Rel j (j+1) from rfl) _
      (show i+(j+1) = n+1 by omega)]
  rfl

variable (C)
local notation "G" i => Functor.obj (CochainComplex.singleFunctor C i) (𝟙_ C)

def insert (i j : ℤ) : (G (i+j)) ⟶ HomologicalComplex.tensorObj (G i) (G j) :=
  mkHomFromSingle ((λ_ (𝟙_ C)).inv ≫
    ((singleObjXSelf (.up ℤ) i (𝟙_ C)).inv ⊗ₘ (singleObjXSelf (.up ℤ) j (𝟙_ C)).inv) ≫
    ιTensorObj (G i) (G j) i j (i+j) rfl) (by
      intro k hk
      change i+j+1 = k at hk
      subst k
      rw [assoc, assoc, ι_diff]
      simp [CochainComplex.singleFunctor])
end

def diagonal (S : Descent (ModuleCat.{u} R)) (i j : ℤ) :
    generator R (i+j) ⟶ S.derived.obj (generator R i, generator R j) :=
  let X := (singlePlus (𝟙_ (ModuleCat.{u} R)) i, singlePlus (𝟙_ (ModuleCat.{u} R)) j)
  DerivedCategory.Plus.Q.map (X := singlePlus (𝟙_ (ModuleCat.{u} R)) (i+j)) (Y := S.bounded.obj X)
    (ObjectProperty.homMk (insert (ModuleCat.{u} R) i j ≫ S.total.inv.app X)) ≫ S.comparison.inv.app X

abbrev H (i : ℤ) := DerivedCategory.Plus.homologyFunctor (ModuleCat.{u} R) i

variable {A B : Type*} [Category* A] [Category* B]
    (S : Descent (ModuleCat.{u} R))
    {U : A ⥤ DerivedCategory.Plus (ModuleCat.{u} R)}
    {W : B ⥤ DerivedCategory.Plus (ModuleCat.{u} R)}
    {Z : A × B ⥤ DerivedCategory.Plus (ModuleCat.{u} R)}
    (t : U.prod W ⋙ S.derived ⟶ Z) (i j : ℤ)

def cupHom {X : A} {Y : B} (f : generator R i ⟶ U.obj X) (g : generator R j ⟶ W.obj Y) :
    generator R (i+j) ⟶ Z.obj (X,Y) :=
  diagonal R S i j ≫ S.derived.map (X := (generator R i, generator R j))
    (Y := (U.obj X,W.obj Y)) (f,g) ≫ t.app (X,Y)

def NaturalCup : Prop :=
  ∃ c : ∀ (X : A) (Y : B), (H R i).obj (U.obj X) → (H R j).obj (W.obj Y) →
      (H R (i+j)).obj (Z.obj (X,Y)),
    (∀ (X : A) (Y : B) (f : generator R i ⟶ U.obj X) (g : generator R j ⟶ W.obj Y),
      c X Y (evalPlus R i f) (evalPlus R j g) = evalPlus R (i+j) (cupHom R S t i j f g)) ∧
    ∀ {X X' : A} {Y Y' : B} (p : X ⟶ X') (q : Y ⟶ Y') x y,
      ((H R (i+j)).map (Z.map (X := (X,Y)) (Y := (X',Y')) (p,q))).hom (c X Y x y) =
        c X' Y' (((H R i).map (U.map p)).hom x) (((H R j).map (W.map q)).hom y)


end GeoVolumeTwo.Etale.Cup
namespace Specs.GeoVolumeTwo.EtaCup
open _root_.GeoVolumeTwo.Etale.Cup

def vectorEvaluation : Prop := ∀ (R : Type u) [Field R] (i : ℤ)
    (K : DerivedCategory.Plus (ModuleCat.{u} R)), Function.Bijective (evalPlus R i (K := K))

def cohomologyNatural : Prop := ∀ (R : Type u) [Field R]
    {A B : Type*} [Category* A] [Category* B]
    (S : Descent (ModuleCat.{u} R))
    {U : A ⥤ DerivedCategory.Plus (ModuleCat.{u} R)}
    {W : B ⥤ DerivedCategory.Plus (ModuleCat.{u} R)}
    {Z : A × B ⥤ DerivedCategory.Plus (ModuleCat.{u} R)}
    (t : U.prod W ⋙ S.derived ⟶ Z) (i j : ℤ), NaturalCup R S t i j

end Specs.GeoVolumeTwo.EtaCup
end

section
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] HasDerivedCategory.standard
namespace GeoVolumeTwo.Etale.Cup
open DerivedCategory.Plus
variable (C : Type*) [Category* C] [Abelian C] [MonoidalCategory C]
    [MonoidalPreadditive C] [HasCoproducts.{0} C]
variable (S : Descent C)
def gen (i : ℤ) := Q.obj (singlePlus (𝟙_ C) i)

def delta (i j : ℤ) : gen C (i+j) ⟶ S.derived.obj (gen C i, gen C j) :=
  let X := (singlePlus (𝟙_ C) i, singlePlus (𝟙_ C) j)
  Q.map (X := singlePlus (𝟙_ C) (i+j)) (Y := S.bounded.obj X)
    (ObjectProperty.homMk (Cup.insert C i j ≫ S.total.inv.app X)) ≫ S.comparison.inv.app X


end GeoVolumeTwo.Etale.Cup

namespace Specs.GeoVolumeTwo.EtaCup
open _root_.GeoVolumeTwo.Etale.Cup HomologicalComplex DerivedCategory.Plus

def derivedSwap : Prop := ∀ (C : Type*) [Category* C] [Abelian C] [MonoidalCategory C]
    [MonoidalPreadditive C] [HasCoproducts.{0} C] [BraidedCategory C] (S : Descent C),
    ∃ (b : totalTensor C ≅ CategoryTheory.Prod.swap _ _ ⋙ totalTensor C)
      (a : S.bounded ≅ CategoryTheory.Prod.swap _ _ ⋙ S.bounded)
      (d : S.derived ≅ CategoryTheory.Prod.swap _ _ ⋙ S.derived),
    (∀ (X Y : CochainComplex.Plus C) (i j n : ℤ) (h : i+j=n),
      ιTensorObj X.obj Y.obj i j n h ≫ (b.hom.app (X,Y)).f n =
        (i*j).negOnePow • ((β_ (X.obj.X i) (Y.obj.X j)).hom ≫
          ιTensorObj Y.obj X.obj j i n (by omega))) ∧
    (∀ X Y, (a.hom.app (X,Y)).hom = S.total.hom.app (X,Y) ≫
      b.hom.app (X,Y) ≫ S.total.inv.app (Y,X)) ∧
    (∀ X Y, d.hom.app (Q.obj X,Q.obj Y) = S.comparison.hom.app (X,Y) ≫
      Q.map (a.hom.app (X,Y)) ≫ S.comparison.inv.app (Y,X)) ∧
    ∀ i j, delta C S i j ≫ d.hom.app (gen C i,gen C j) =
      (i*j).negOnePow • (eqToHom (congrArg (gen C) (add_comm i j)) ≫ delta C S j i)

end Specs.GeoVolumeTwo.EtaCup
end

section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] HasDerivedCategory.standard
namespace GeoVolumeTwo.Etale.Cup
open HomologicalComplex DerivedCategory.Plus
namespace Classes
variable {D : Type*} [Category* D] [Abelian D] [MonoidalCategory D]
  [MonoidalPreadditive D] [HasCoproducts.{0} D] (T : Descent D)

def multiply {i j : ℤ} {K M : DerivedCategory.Plus D} (f : gen D i ⟶ K) (g : gen D j ⟶ M) :
    gen D (i+j) ⟶ T.derived.obj (K,M) :=
  delta D T i j ≫ T.derived.map (X := (gen D i,gen D j)) (Y := (K,M)) (f,g)

variable (R : Type u) [Field R] (S : Descent (ModuleCat.{u} R))
    {L : DerivedCategory.Plus (ModuleCat.{u} R) ⥤ DerivedCategory.Plus D}
    {G : DerivedCategory.Plus D ⥤ DerivedCategory.Plus (ModuleCat.{u} R)}
    (b : L ⊣ G) (e : L.prod L ⋙ T.derived ≅ S.derived ⋙ L)
    (s : ∀ i, gen D i ≅ L.obj (generator R i))

def transpose {i : ℤ} {K : DerivedCategory.Plus D} (f : generator R i ⟶ G.obj K) :
    gen D i ⟶ K := (s i).hom ≫ (b.homEquiv _ _).symm f

def Compatible : Prop := ∀ i j,
    delta D T i j ≫ T.derived.map (X := (gen D i,gen D j))
      (Y := (L.obj (generator R i),L.obj (generator R j)))
      ((s i).hom,(s j).hom) ≫ e.hom.app (generator R i,generator R j) =
    (s (i+j)).hom ≫ L.map (diagonal R S i j)

def recast {n m : ℤ} (h : m = n) {K : DerivedCategory.Plus (ModuleCat.{u} R)}
    (v : (H R n).obj K) : (H R m).obj K := h.symm ▸ v

def Signed (d : T.derived ≅ CategoryTheory.Prod.swap _ _ ⋙ T.derived) : Prop :=
  ∀ (i j : ℤ) (K M : DerivedCategory.Plus D)
    (f : generator R i ⟶ G.obj K) (g : generator R j ⟶ G.obj M),
    ((H R (i+j)).map (G.map (d.hom.app (K,M)))).hom
        (evalPlus R (i+j) (cupHom R S (pair b e b.counit b.counit) i j f g)) =
      (i*j).negOnePow • recast R (add_comm i j) (K := G.obj (T.derived.obj (M,K)))
        (evalPlus R (j+i) (cupHom R S (pair b e b.counit b.counit) j i g f))

end Classes
def IsSwap {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C]
    [MonoidalPreadditive C] [HasCoproducts.{0} C] [BraidedCategory C] (S : Descent C)
    (d : S.derived ≅ CategoryTheory.Prod.swap _ _ ⋙ S.derived) : Prop :=
    ∃ (b : totalTensor C ≅ CategoryTheory.Prod.swap _ _ ⋙ totalTensor C)
      (a : S.bounded ≅ CategoryTheory.Prod.swap _ _ ⋙ S.bounded),
    (∀ (X Y : CochainComplex.Plus C) (i j n : ℤ) (h : i+j=n),
      ιTensorObj X.obj Y.obj i j n h ≫ (b.hom.app (X,Y)).f n =
        (i*j).negOnePow • ((β_ (X.obj.X i) (Y.obj.X j)).hom ≫
          ιTensorObj Y.obj X.obj j i n (by omega))) ∧
    (∀ X Y, (a.hom.app (X,Y)).hom = S.total.hom.app (X,Y) ≫
      b.hom.app (X,Y) ≫ S.total.inv.app (Y,X)) ∧
    (∀ X Y, d.hom.app (Q.obj X,Q.obj Y) = S.comparison.hom.app (X,Y) ≫
      Q.map (a.hom.app (X,Y)) ≫ S.comparison.inv.app (Y,X)) ∧
    ∀ i j, delta C S i j ≫ d.hom.app (gen C i,gen C j) =
      (i*j).negOnePow • (eqToHom (congrArg (gen C) (add_comm i j)) ≫ delta C S j i)

end GeoVolumeTwo.Etale.Cup

end
