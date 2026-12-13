import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaCupSigned
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaCupUnit
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaCupAssoc

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory GeoVolumeTwo.Etale
open GeoVolumeTwo.Etale.Cup GeoVolumeTwo.Etale.Cup.Classes DerivedCategory.Plus
open HomologicalComplex Functor.LaxMonoidal
universe u
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] HasDerivedCategory.standard GeoVolumeTwo.Etale.tensorW
  Sheaf.monoidalCategory Sheaf.symmetricCategory

namespace GeoVolumeTwo.Etale.Cup
section
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [MonoidalCategory C] [MonoidalCategory D]
    [MonoidalPreadditive C] [MonoidalPreadditive D]
    [HasCoproducts.{0} C] [HasCoproducts.{0} D]
    (F : C ⥤ D) [F.Additive]
    (S : Descent C) (T : Descent D) {L : DerivedCategory.Plus C ⥤ DerivedCategory.Plus D}
local notation "A" => F.mapCochainComplexPlus
local notation "B" => F.mapHomologicalComplex (ComplexShape.up ℤ)

/-- On complexes the comparison acts by the specified tensor map on each
summand. The next two equations transport precisely this map to the two
chosen bounded tensors and their localizations. -/
def Induced (m : ∀ X Y, F.obj X ⊗ F.obj Y ⟶ F.obj (X ⊗ Y))
    (r : Q ⋙ L ≅ A ⋙ Q) (e : L.prod L ⋙ T.derived ≅ S.derived ⋙ L) : Prop :=
  ∀ X Y : CochainComplex.Plus C,
    ∃ (v : HomologicalComplex.tensorObj ((B).obj X.obj) ((B).obj Y.obj) ≅ (B).obj (HomologicalComplex.tensorObj X.obj Y.obj))
      (w : T.bounded.obj ((A).obj X,(A).obj Y) ≅ (A).obj (S.bounded.obj (X,Y))),
    (∀ (i j n : ℤ) (h : i+j=n),
      ιTensorObj ((B).obj X.obj) ((B).obj Y.obj) i j n h ≫ v.hom.f n =
        m (X.obj.X i) (Y.obj.X j) ≫ F.map (ιTensorObj X.obj Y.obj i j n h)) ∧
    w.hom.hom = T.total.hom.app ((A).obj X,(A).obj Y) ≫ v.hom ≫
      (B).map (S.total.inv.app (X,Y)) ∧
    e.hom.app (Q.obj X,Q.obj Y) =
      T.derived.map (X := (L.obj (Q.obj X),L.obj (Q.obj Y)))
        (Y := (Q.obj ((A).obj X),Q.obj ((A).obj Y))) (r.hom.app X,r.hom.app Y) ≫
      T.comparison.hom.app ((A).obj X,(A).obj Y) ≫ Q.map w.hom ≫
      r.inv.app (S.bounded.obj (X,Y)) ≫ L.map (S.comparison.inv.app (X,Y))

/-- The comparison on the degree i generator is induced by the specified
map of tensor units, with no independent scalar in any degree. -/
def OnSingles (u : 𝟙_ D ⟶ F.obj (𝟙_ C)) (r : Q ⋙ L ≅ A ⋙ Q)
    (s : ∀ i, gen D i ≅ L.obj (gen C i)) : Prop :=
  ∀ i, ∃ σ : singlePlus (𝟙_ D) i ≅ (A).obj (singlePlus (𝟙_ C) i),
    (singleObjXSelf (.up ℤ) i (𝟙_ D)).inv ≫ σ.hom.hom.f i =
      u ≫ F.map (singleObjXSelf (.up ℤ) i (𝟙_ C)).inv ∧
    (s i).hom = Q.map σ.hom ≫ r.inv.app (singlePlus (𝟙_ C) i)
end

section
variable (X : Scheme.{u}) (R : Type u) [Field R]
local notation "D" => ModSheaf X R
local notation "F" => constantMod X R

abbrev terminalObject : X.Etale := MorphismProperty.Over.mk ⊤ (𝟙 X) (by infer_instance)

/-- The tensor map of the constant sheaf, via sheafification of the
pointwise identity on the tensor of the two constant presheaves. -/
def constantTensor (M N : (ModuleCat.{u} R)) : (F).obj M ⊗ (F).obj N ⟶ (F).obj (M ⊗ N) :=
  let P : (ModuleCat.{u} R) ⥤ X.Etaleᵒᵖ ⥤ (ModuleCat.{u} R) := Functor.const _
  let J := presheafToSheaf X.smallEtaleTopology (ModuleCat.{u} R)
  μ J (P.obj M) (P.obj N) ≫ J.map (X := P.obj M ⊗ P.obj N) (Y := P.obj (M ⊗ N))
    { app := fun _ => 𝟙 (M ⊗ N)
      naturality := by intros; simp [P] }

variable [EnoughInjectives (ModuleCat.{u} R)] [∀ Y : Scheme.{u}, EnoughInjectives (ModSheaf Y R)]

/-- The map out of the degree-zero single sends 1 to the section obtained
by sheafifying the constant section 1 at the identity étale object. The last
arrow is the ordinary-to-derived comparison for global sections. -/
def SectionOne (w : generator R 0 ⟶ (Derived.RGamma (ModuleCat.{u} R) X).obj (gen D 0)) : Prop :=
  ∃ v : singlePlus (𝟙_ (ModuleCat.{u} R)) 0 ⟶ (Derived.sections (ModuleCat.{u} R) X).mapCochainComplexPlus.obj (singlePlus (𝟙_ D) 0),
    (singleObjXSelf (.up ℤ) 0 (𝟙_ (ModuleCat.{u} R))).inv ≫ v.hom.f 0 ≫
      (Derived.sections (ModuleCat.{u} R) X).map (singleObjXSelf (.up ℤ) 0 (𝟙_ D)).hom =
        (toSheafify X.smallEtaleTopology ((Functor.const X.Etaleᵒᵖ).obj (𝟙_ (ModuleCat.{u} R)))).app
          (Opposite.op (terminalObject X)) ∧
    w = Q.map v ≫ (Derived.sections (ModuleCat.{u} R) X).rightDerivedFunctorPlusUnit.app (singlePlus (𝟙_ D) 0)

variable [MonoidalPreadditive (ModSheaf X R)] [HasCoproducts.{0} (ModSheaf X R)]
    (S : Descent (ModuleCat.{u} R)) (T : Descent (ModSheaf X R)) [(constantMod X R).Additive]
local notation "L" => Derived.derive (F)

def Normalized (b : L ⊣ Derived.RGamma (ModuleCat.{u} R) X) (e : (L).prod L ⋙ T.derived ≅ S.derived ⋙ L)
    (s : ∀ i, gen D i ≅ (L).obj (generator R i)) : Prop :=
  (∃ ht : IsTerminal (terminalObject X),
    Derived.compatible (show (F) ⊣ Derived.sections (ModuleCat.{u} R) X from
      constantSheafAdj X.smallEtaleTopology (ModuleCat.{u} R) ht) b) ∧
  (∃ r : Q ⋙ L ≅ (F).mapCochainComplexPlus ⋙ Q,
    r.inv = (F).rightDerivedFunctorPlusUnit ∧
    Induced (F) S T (constantTensor X R) r e ∧ OnSingles (F) (𝟙 _) r s) ∧
  Compatible T R S e s
end

section Laws
variable {D : Type*} [Category* D] [Abelian D] [MonoidalCategory D]
    [MonoidalPreadditive D] [HasCoproducts.{0} D]
    (R : Type u) [Field R] (S : Descent (ModuleCat.{u} R)) (T : Descent D)
    {L : DerivedCategory.Plus (ModuleCat.{u} R) ⥤ DerivedCategory.Plus D}
    {G : DerivedCategory.Plus D ⥤ DerivedCategory.Plus (ModuleCat.{u} R)}
    (b : L ⊣ G) (e : L.prod L ⋙ T.derived ≅ S.derived ⋙ L)
    (s : ∀ i, gen D i ≅ L.obj (generator R i))
    (w : generator R 0 ⟶ G.obj (gen D 0))
local notation "t" => pair b e b.counit b.counit

/-- Both unitors are identified on complexes, and both equations use w. -/
def Unital : Prop :=
  ∃ (_ : ∀ X, PreservesColimit (Functor.empty.{0} D) ((curriedTensor D).obj X))
    (_ : ∀ X, PreservesColimit (Functor.empty.{0} D) ((curriedTensor D).flip.obj X))
    (l : Units.left (gen D 0) ⋙ T.derived ≅ 𝟭 _)
    (r : Units.right (gen D 0) ⋙ T.derived ≅ 𝟭 _),
  (∀ X : CochainComplex.Plus D,
    let U := singlePlus (𝟙_ D) 0
    l.inv.app (Q.obj X) = Q.map (X := X) (Y := T.bounded.obj (U,X))
      (ObjectProperty.homMk ((HomologicalComplex.leftUnitor X.obj).inv ≫
        T.total.inv.app (U,X))) ≫ T.comparison.inv.app (U,X)) ∧
  (∀ X : CochainComplex.Plus D,
    let U := singlePlus (𝟙_ D) 0
    r.inv.app (Q.obj X) = Q.map (X := X) (Y := T.bounded.obj (X,U))
      (ObjectProperty.homMk ((HomologicalComplex.rightUnitor X.obj).inv ≫
        T.total.inv.app (X,U))) ≫ T.comparison.inv.app (X,U)) ∧
  ∀ (i : ℤ) (K : DerivedCategory.Plus D) (f : generator R i ⟶ G.obj K),
    ((H R (0+i)).map (G.map (l.hom.app K))).hom
      (evalPlus R (0+i) (cupHom R S t 0 i w f)) =
      recast R (zero_add i) (K := G.obj K) (evalPlus R i f) ∧
    ((H R (i+0)).map (G.map (r.hom.app K))).hom
      (evalPlus R (i+0) (cupHom R S t i 0 f w)) =
      recast R (add_zero i) (K := G.obj K) (evalPlus R i f)

open Triple in
def Associative : Prop :=
  ∃ (_ : ∀ M : D, PreservesColimitsOfSize.{0,0} (tensorLeft M))
    (_ : ∀ M : D, PreservesColimitsOfSize.{0,0} (tensorRight M))
    (a : left T.bounded ≅ right T.bounded) (d : left T.derived ≅ right T.derived),
    (∀ X Y Z : CochainComplex.Plus D,
      (cmpL (U := allTensor D) T.total.symm).hom.app (X,Y,Z) ≫ (a.hom.app (X,Y,Z)).hom =
      (HomologicalComplex.associator X.obj Y.obj Z.obj).hom ≫
        (cmpR (U := allTensor D) T.total.symm).hom.app (X,Y,Z)) ∧
    (∀ X Y Z : CochainComplex.Plus D,
      (cmpL T.comparison).hom.app (X,Y,Z) ≫ Q.map (a.hom.app (X,Y,Z)) =
      d.hom.app (Q.obj X,Q.obj Y,Q.obj Z) ≫ (cmpR T.comparison).hom.app (X,Y,Z)) ∧
    ∀ (i j k : ℤ) (K M N : DerivedCategory.Plus D)
      (f : generator R i ⟶ G.obj K) (g : generator R j ⟶ G.obj M) (h : generator R k ⟶ G.obj N),
      ((H R (i+j+k)).map (G.map (d.hom.app (K,M,N)))).hom
        (evalPlus R (i+j+k) (cupHom R S t (i+j) k (cupHom R S t i j f g) h)) =
      recast R (add_assoc i j k) (K := G.obj ((right T.derived).obj (K,M,N)))
        (evalPlus R (i+(j+k)) (cupHom R S t i (j+k) f (cupHom R S t j k g h)))

/-- The same counit pairing in all the identities. Evaluation at 1 on
a single represents every cohomology element uniquely by vectorEvaluation. -/
def Laws [BraidedCategory D] : Prop :=
  (∀ i j, NaturalCup R S t i j) ∧
  (∀ (i j : ℤ) (K M : DerivedCategory.Plus D)
    (f : generator R i ⟶ G.obj K) (g : generator R j ⟶ G.obj M),
    transpose R b s (cupHom R S t i j f g) =
      multiply T (transpose R b s f) (transpose R b s g)) ∧
  transpose R b s w = 𝟙 _ ∧ Unital R S T b e w ∧ Associative R S T b e ∧
  ∃ d : T.derived ≅ CategoryTheory.Prod.swap _ _ ⋙ T.derived,
    IsSwap T d ∧ Signed T R S b e d
end Laws

def Realized (X : Scheme.{u}) (R : Type u) [Field R]
    [EnoughInjectives (ModuleCat.{u} R)] [∀ Y : Scheme.{u}, EnoughInjectives (ModSheaf Y R)]
    [MonoidalPreadditive (ModSheaf X R)] [HasCoproducts.{0} (ModSheaf X R)]
    (S : Descent (ModuleCat.{u} R)) (T : Descent (ModSheaf X R)) : Prop :=
  ∃ (_ : (constantMod X R).Additive)
    (b : Derived.derive (constantMod X R) ⊣ Derived.RGamma (ModuleCat.{u} R) X)
    (e : (Derived.derive (constantMod X R)).prod (Derived.derive (constantMod X R)) ⋙
      T.derived ≅ S.derived ⋙ Derived.derive (constantMod X R))
    (s : ∀ i, gen (ModSheaf X R) i ≅ (Derived.derive (constantMod X R)).obj (generator R i))
    (w : generator R 0 ⟶ (Derived.RGamma (ModuleCat.{u} R) X).obj (gen (ModSheaf X R) 0)),
    Normalized X R S T b e s ∧ SectionOne X R w ∧ Laws R S T b e s w

end GeoVolumeTwo.Etale.Cup

namespace GeoVolumeTwo.Etale.Cup

/-- The map on sections is restriction along the unique map from the
base change of the final object to the final object. -/
def OnSections {X Z : Scheme.{u}} (p : Z ⟶ X) (R : Type u) [Field R]
    (c : continuousChange.{u})
    (i : direct (ModuleCat.{u} R) c p ⋙ Derived.sections (ModuleCat.{u} R) X ≅
      Derived.sections (ModuleCat.{u} R) Z) : Prop :=
  ∃ ht : IsTerminal (terminalObject Z), ∀ M : ModSheaf Z R,
    i.inv.app M = M.obj.map (ht.from ((change p).obj (terminalObject X))).op

section
variable {A B D : Type*} [Category* A] [Category* B] [Category* D] [Abelian D]
    [MonoidalCategory D] [MonoidalPreadditive D] [HasCoproducts.{0} D]
    (R : Type u) [Field R] (S : Descent (ModuleCat.{u} R)) (T : Descent D)
    {L : DerivedCategory.Plus (ModuleCat.{u} R) ⥤ DerivedCategory.Plus D}
    {G : DerivedCategory.Plus D ⥤ DerivedCategory.Plus (ModuleCat.{u} R)}
    (b : L ⊣ G) (e : L.prod L ⋙ T.derived ≅ S.derived ⋙ L)
    {U : A ⥤ DerivedCategory.Plus (ModuleCat.{u} R)}
    {V : B ⥤ DerivedCategory.Plus (ModuleCat.{u} R)}
    {P : A ⥤ DerivedCategory.Plus D} {Z : B ⥤ DerivedCategory.Plus D}
    (p : U ⋙ L ⟶ P) (q : V ⋙ L ⟶ Z)

/-- The adjoint of the tensor of the two maps gives the ordinary cup
after applying their transposes to the two classes. -/
def AfterPullback : Prop :=
  (∀ K M, (pair b e p q).app (K,M) =
    b.homEquiv _ _ (e.inv.app (U.obj K,V.obj M) ≫
      T.derived.map (X := (L.obj (U.obj K),L.obj (V.obj M))) (Y := (P.obj K,Z.obj M))
        (p.app K,q.app M))) ∧
  (∀ i j, NaturalCup R S (pair b e p q) i j) ∧
  ∀ (i j : ℤ) (K : A) (M : B)
    (f : generator R i ⟶ U.obj K) (g : generator R j ⟶ V.obj M),
    cupHom R S (pair b e p q) i j f g =
      cupHom R S (pair b e b.counit b.counit) i j
        (f ≫ b.homEquiv _ _ (p.app K)) (g ≫ b.homEquiv _ _ (q.app M))
end
end GeoVolumeTwo.Etale.Cup

namespace Specs.GeoVolumeTwo.EtaCup
open _root_.GeoVolumeTwo.Etale.Derived

def cupLaws : Prop := ∀ (X : Scheme.{u}) (R : Type u) [Field R] [Finite R]
    [EnoughInjectives (ModuleCat.{u} R)] [∀ Y : Scheme.{u}, EnoughInjectives (ModSheaf Y R)]
    [MonoidalPreadditive (ModSheaf X R)] [HasCoproducts.{0} (ModSheaf X R)]
    (S : Descent (ModuleCat.{u} R)) (T : Descent (ModSheaf X R)), Realized X R S T

/-- Existence with no hypotheses beyond the scheme and finite field. -/
def cupExists : Prop := ∀ (X : Scheme.{u}) (R : Type u) [Field R] [Finite R],
    ∃ (_ : EnoughInjectives (ModuleCat.{u} R)) (_ : ∀ Y : Scheme.{u}, EnoughInjectives (ModSheaf Y R))
      (_ : MonoidalPreadditive (ModSheaf X R)) (_ : HasCoproducts.{0} (ModSheaf X R))
      (S : Descent (ModuleCat.{u} R)) (T : Descent (ModSheaf X R)), Realized X R S T

def pullComparison : Prop := ∀ (X Y : Scheme.{u}) (f : X ⟶ Y)
    (R : Type u) [Field R] [Finite R] [∀ U : Scheme.{u}, EnoughInjectives (ModSheaf U R)]
    (c : continuousChange.{u}) (s : System (ModuleCat.{u} R) c)
    [MonoidalPreadditive (ModSheaf X R)] [HasCoproducts.{0} (ModSheaf X R)]
    [MonoidalPreadditive (ModSheaf Y R)] [HasCoproducts.{0} (ModSheaf Y R)]
    (T : Descent (ModSheaf Y R)) (U : Descent (ModSheaf X R)),
    let F := inverseImage (ModuleCat.{u} R) f
    letI := s.add f
    ∃ (_ : F.Monoidal) (r : Q ⋙ s.pull f ≅ F.mapCochainComplexPlus ⋙ Q)
      (e : (s.pull f).prod (s.pull f) ⋙ U.derived ≅ T.derived ⋙ s.pull f),
      r.inv = F.rightDerivedFunctorPlusUnit ∧ Induced F T U (μ F) r e

/-- Works for all choices in cupLaws, with projections of a fibre product
as a special case. Both global-sections comparisons are fixed on sections. -/
def exteriorCup : Prop := ∀ (X Y Z : Scheme.{u}) (p : Z ⟶ X) (q : Z ⟶ Y)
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
      S.derived ⋙ derive (constantMod Z R)),
    ∃ (i : direct (ModuleCat.{u} R) c p ⋙ sections (ModuleCat.{u} R) X ≅ sections (ModuleCat.{u} R) Z)
      (j : direct (ModuleCat.{u} R) c q ⋙ sections (ModuleCat.{u} R) Y ≅ sections (ModuleCat.{u} R) Z)
      (_ : IsIso (comparison i)) (_ : IsIso (comparison j)),
    OnSections p R c i ∧ OnSections q R c j ∧
    let l := (conjugateIsoEquiv (a.comp (s.derivedAdj p)) d).symm (asIso (comparison i)).symm
    let r := (conjugateIsoEquiv (b.comp (s.derivedAdj q)) d).symm (asIso (comparison j)).symm
    AfterPullback R S T d e (pulledCounit a l) (pulledCounit b r)

end Specs.GeoVolumeTwo.EtaCup
end
