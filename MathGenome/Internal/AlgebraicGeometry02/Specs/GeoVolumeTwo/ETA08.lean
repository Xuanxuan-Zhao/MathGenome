import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaProjection
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaConstantTensor

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory DerivedCategory.Plus
open GeoVolumeTwo.Etale GeoVolumeTwo.Etale.Derived GeoVolumeTwo.Etale.Cup
open GeoVolumeTwo.Etale.Cup.Classes Category
universe u
noncomputable section
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] HasDerivedCategory.standard GeoVolumeTwo.Etale.tensorW
  Sheaf.monoidalCategory Sheaf.symmetricCategory

namespace GeoVolumeTwo.Etale.Kunneth
/-- The tensor comparison for the constant functor on the product, computed
by first forming constant sheaves on Y and then pulling back along q. -/
def viaProjection {C D E : Type*} [Category* C] [Category* D] [Category* E]
    {S : C × C ⥤ C} {T : D × D ⥤ D} {U : E × E ⥤ E}
    {B : C ⥤ D} {L : D ⥤ E} {J : C ⥤ E}
    (e : B.prod B ⋙ T ≅ S ⋙ B) (m : L.prod L ⋙ U ≅ T ⋙ L)
    (r : J ≅ B ⋙ L) : J.prod J ⋙ U ≅ S ⋙ J :=
  Functor.isoWhiskerRight (NatIso.prod r r) U ≪≫
    Functor.isoWhiskerLeft (B.prod B) m ≪≫ Functor.isoWhiskerRight e L ≪≫ Functor.isoWhiskerLeft S r.symm
end GeoVolumeTwo.Etale.Kunneth

namespace GeoVolumeTwo.Etale.Kunneth
open HomologicalComplex
variable (R : Type u) [Field R]
abbrev Coeff := ModuleCat.{u} R
local notation "C" => Coeff R
local notation "D" => DerivedCategory.Plus C
abbrev Diag (n : ℤ) := {p : ℤ × ℤ // p.1 + p.2 = n}
abbrev terms (X Y : D) (n : ℤ) (p : Diag n) :=
  (H R p.val.1).obj X ⊗ (H R p.val.2).obj Y

def Decomposition (S : Descent C) (X Y Z : D) (a : S.derived.obj (X,Y) ⟶ Z) : Prop :=
  ∃ e : ∀ n, ∐ (terms R X Y n) ≅ (H R n).obj Z,
    ∀ (i j : ℤ) (f : generator R i ⟶ X) (g : generator R j ⟶ Y),
    (Sigma.ι (terms R X Y (i+j)) ⟨(i,j),rfl⟩ ≫ (e (i+j)).hom).hom
      (TensorProduct.tmul R (evalPlus R i f) (evalPlus R j g)) =
    evalPlus R (i+j) (diagonal R S i j ≫ S.derived.map
      (X := (generator R i,generator R j)) (Y := (X,Y)) (f,g) ≫ a)

end GeoVolumeTwo.Etale.Kunneth

namespace GeoVolumeTwo.Etale.Kunneth
section
variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C]
  [MonoidalPreadditive C] [HasCoproducts.{0} C] (T : Descent C)
  [IsIso (delta C T 0 0)]
variable {i j k l : ℤ}
/-- Classes with unit coefficients, represented by arrows from a shifted unit. -/
abbrev Cl (C : Type*) [Category* C] [Abelian C] [MonoidalCategory C] (i : ℤ) :=
  gen C i ⟶ gen C 0
/-- Multiply coefficients by identifying the tensor of the two degree-zero
units with the unit via the inverse of the canonical diagonal. -/
def prodClass (f : Cl C i) (g : Cl C j) : Cl C (i+j) :=
  multiply T f g ≫ inv (delta C T 0 0)
def move (h : i = j) (f : Cl C j) : Cl C i :=
  eqToHom (congrArg (gen C) h) ≫ f
end

section
variable (R : Type u) [Field R] (S : Descent (ModuleCat.{u} R))
  {C D E : Type*}
  [Category* C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C] [HasCoproducts.{0} C]
  [Category* D] [Abelian D] [MonoidalCategory D] [MonoidalPreadditive D] [HasCoproducts.{0} D]
  [Category* E] [Abelian E] [MonoidalCategory E] [MonoidalPreadditive E] [HasCoproducts.{0} E]
  (T : Descent C) (U : Descent D) (V : Descent E)
  {A : DerivedCategory.Plus (ModuleCat.{u} R) ⥤ DerivedCategory.Plus C}
  {B : DerivedCategory.Plus (ModuleCat.{u} R) ⥤ DerivedCategory.Plus D}
  {J : DerivedCategory.Plus (ModuleCat.{u} R) ⥤ DerivedCategory.Plus E}
  {G : DerivedCategory.Plus C ⥤ DerivedCategory.Plus (ModuleCat.{u} R)}
  {H' : DerivedCategory.Plus D ⥤ DerivedCategory.Plus (ModuleCat.{u} R)}
  {K : DerivedCategory.Plus E ⥤ DerivedCategory.Plus (ModuleCat.{u} R)}
  (a : A ⊣ G) (b : B ⊣ H') (d : J ⊣ K)
  (x : ∀ i, gen C i ≅ A.obj (generator R i))
  (y : ∀ i, gen D i ≅ B.obj (generator R i))
  (z : ∀ i, gen E i ≅ J.obj (generator R i))
  {P : DerivedCategory.Plus C ⥤ DerivedCategory.Plus E}
  {L : DerivedCategory.Plus D ⥤ DerivedCategory.Plus E}
  (l : J ≅ A ⋙ P) (r : J ≅ B ⋙ L)
  (w : ∀ i, gen E i ≅ P.obj (gen C i))
  (t : ∀ i, gen E i ≅ L.obj (gen D i))
  (v : J.prod J ⋙ V.derived ≅ S.derived ⋙ J)
  {i j k n : ℤ}

def Aligned : Prop := ∀ i, (z i).hom ≫ l.hom.app (generator R i) =
    (w i).hom ≫ P.map (x i).hom

def fromCl (f : Cl C i) : generator R i ⟶ G.obj (gen C 0) :=
  a.homEquiv _ _ ((x i).inv ≫ f)

/-- The exterior product on classes under adjunction. The last two arrows
identify the two pulled units with the unit on the product and multiply. -/
def exteriorCl [IsIso (delta E V 0 0)] (f : Cl C i) (g : Cl D j) : Cl E (i+j) :=
  transpose R d z
    (cupHom R S (pair d v (pulledCounit a l) (pulledCounit b r)) i j
      (fromCl R a x f) (fromCl R b y g)) ≫
    V.derived.map (X := (P.obj (gen C 0),L.obj (gen D 0))) (Y := (gen E 0,gen E 0))
      ((w 0).inv,(t 0).inv) ≫ inv (delta E V 0 0)

def SignedExterior [IsIso (delta C T 0 0)] [IsIso (delta D U 0 0)] [IsIso (delta E V 0 0)] : Prop :=
  let e := fun {i j : ℤ} (f : Cl C i) (g : Cl D j) => exteriorCl R S V a b d x y z l r w t v f g
  ∀ (i j k n : ℤ) (f : Cl C i) (g : Cl D j) (h : Cl C k) (u : Cl D n),
    prodClass V (e f g) (e h u) =
      (j*k).negOnePow • move (by omega : i+j+(k+n)=i+k+(j+n))
        (e (prodClass T f h) (prodClass U g u))

end
end GeoVolumeTwo.Etale.Kunneth

namespace Specs.GeoVolumeTwo.ETA08
open _root_.GeoVolumeTwo.Etale.Kunneth

/-- One natural transformation on all coefficient pairs. The tensor
comparison on Z uses the factorization of its structure map through Y. -/
def derivedFormula : Prop :=
  ∀ (R : Type u) [Field R] [Finite R] (k : Type u) [Field k] [IsAlgClosed k]
    {X Y Z : Scheme.{u}} {a : X ⟶ Spec (.of k)} [IsProper a]
    {b : Y ⟶ Spec (.of k)} [IsProper b] {p : Z ⟶ X} {q : Z ⟶ Y}
    (_ : IsPullback p q a b),
  ∃ (_ : EnoughInjectives (ModuleCat.{u} R)) (_ : ∀ W : Scheme.{u}, EnoughInjectives (ModSheaf W R))
    (c : continuousChange.{u}) (s : System (ModuleCat.{u} R) c)
    (_ : MonoidalPreadditive (ModSheaf X R)) (_ : HasCoproducts.{0} (ModSheaf X R))
    (_ : MonoidalPreadditive (ModSheaf Y R)) (_ : HasCoproducts.{0} (ModSheaf Y R))
    (_ : MonoidalPreadditive (ModSheaf Z R)) (_ : HasCoproducts.{0} (ModSheaf Z R))
    (S : Descent (ModuleCat.{u} R)) (D : Descent (ModSheaf X R))
    (T : Descent (ModSheaf Y R)) (U : Descent (ModSheaf Z R))
    (_ : (constantMod X R).Additive) (_ : (constantMod Y R).Additive) (_ : (constantMod Z R).Additive)
    (A : derive (constantMod X R) ⊣ RGamma (ModuleCat.{u} R) X)
    (B : derive (constantMod Y R) ⊣ RGamma (ModuleCat.{u} R) Y)
    (J : derive (constantMod Z R) ⊣ RGamma (ModuleCat.{u} R) Z)
    (i : direct (ModuleCat.{u} R) c p ⋙ sections (ModuleCat.{u} R) X ≅ sections (ModuleCat.{u} R) Z)
    (j : direct (ModuleCat.{u} R) c q ⋙ sections (ModuleCat.{u} R) Y ≅ sections (ModuleCat.{u} R) Z)
    (_ : IsIso (comparison i)) (_ : IsIso (comparison j))
    (e : (derive (constantMod Y R)).prod (derive (constantMod Y R)) ⋙ T.derived ≅
      S.derived ⋙ derive (constantMod Y R))
    (m : (s.pull q).prod (s.pull q) ⋙ U.derived ≅ T.derived ⋙ s.pull q),
    (∃ e' t, Normalized X R S D A e' t) ∧ (∃ t, Normalized Y R S T B e t) ∧
    (∃ e' t, Normalized Z R S U J e' t) ∧
    Projection.TensorPull R s q T U m ∧ OnSections p R c i ∧ OnSections q R c j ∧
    let l := (conjugateIsoEquiv (A.comp (s.derivedAdj p)) J).symm (asIso (comparison i)).symm
    let r := (conjugateIsoEquiv (B.comp (s.derivedAdj q)) J).symm (asIso (comparison j)).symm
    let v := viaProjection e m r
    AfterPullback R S U J v (pulledCounit A l) (pulledCounit B r) ∧
    (∃ ex ez x y z w t, Normalized X R S D A ex x ∧ Normalized Y R S T B e y ∧
      Normalized Z R S U J ez z ∧ Compatible U R S v z ∧
      Aligned R x z l w ∧ Aligned R y z r t ∧
      ∃ (_ : IsIso (delta (ModSheaf X R) D 0 0)) (_ : IsIso (delta (ModSheaf Y R) T 0 0))
        (_ : IsIso (delta (ModSheaf Z R) U 0 0)),
        SignedExterior R S D T U A B J x y z l r w t v) ∧
    constructibleMod (𝟙_ (ModSheaf Y R)) ∧
    ∀ (F : ModSheaf X R) (G : ModSheaf Y R), constructibleMod G →
      IsIso ((pair J v (pulledCounit A l) (pulledCounit B r)).app (Low.one F,Low.one G))

/-- Applies to the exterior isomorphism of derivedFormula, with a the component
of pair. Its value on a tensor is exactly the class defining cupHom. -/
def degreeFormula : Prop :=
  ∀ (R : Type u) [Field R] (S : Descent (ModuleCat.{u} R))
    (X Y Z : DerivedCategory.Plus (ModuleCat.{u} R)) (a : S.derived.obj (X,Y) ⟶ Z),
    IsIso a → Decomposition R S X Y Z a
end Specs.GeoVolumeTwo.ETA08
