import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaProjection
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaConstantTensor
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ETA08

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
open HomologicalComplex
variable (R : Type u) [Field R]
local notation "C" => Coeff R
local notation "D" => DerivedCategory.Plus C
open private liftMap ev_map from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaCupFoundation

abbrev ZeroDifferential (K : CochainComplex C ℤ) := ∀ i j, K.d i j = 0

lemma model (X : D) :
    ∃ K : CochainComplex.Plus C, ZeroDifferential R K.obj ∧ Nonempty (Q.obj K ≅ X) := by
  have := Localization.essSurj (Q : CochainComplex.Plus C ⥤ D) (CochainComplex.Plus.quasiIso C)
  let L : CochainComplex.Plus C := Q.objPreimage X
  let M : CochainComplex C ℤ := { X := fun i => L.obj.homology i, d := fun _ _ => 0 }
  obtain ⟨n,hn⟩ := L.property
  have hM : M.IsStrictlyGE n := by
    rw [CochainComplex.isStrictlyGE_iff]
    intro i hi
    exact CochainComplex.isZero_of_isGE L.obj n i hi
  let K : CochainComplex.Plus C := ⟨M,n,hM⟩
  have hp : ∀ i, Projective (L.obj.homology i) := fun i => ModuleCat.projective_of_free (Module.Free.chooseBasis R (L.obj.homology i))
  let s := fun i => Projective.factorThru (𝟙 (L.obj.homology i)) (L.obj.homologyπ i)
  let f : M ⟶ L.obj :=
    { f := fun i => s i ≫ L.obj.iCycles i
      comm' := by intros; simp [M] }
  have h : QuasiIso f := by
    constructor
    intro i
    rw [quasiIsoAt_iff_isIso_homologyMap]
    have hm := M.isIso_homologyπ _ i rfl rfl
    have hi := M.isIso_iCycles i _ rfl rfl
    have eq : M.homologyπ i ≫ homologyMap f i = M.iCycles i := by
      rw [homologyπ_naturality]
      have eq : cyclesMap f i = M.iCycles i ≫ s i := by
        rw [← cancel_mono (L.obj.iCycles i),cyclesMap_i,assoc]
      rw [eq,assoc,Projective.factorThru_comp,comp_id]
    have : IsIso (M.homologyπ i ≫ homologyMap f i) := eq.symm ▸ hi
    exact IsIso.of_isIso_comp_left (M.homologyπ i) _
  let u : K ⟶ L := ObjectProperty.homMk f
  have : IsIso (Q.map u) := by
    exact Localization.inverts Q (CochainComplex.Plus.quasiIso C) u h
  exact ⟨K,fun _ _ => rfl,⟨asIso (Q.map u) ≪≫ Q.objObjPreimageIso X⟩⟩

def coordinates (K : CochainComplex.Plus C) (h : ZeroDifferential R K.obj) (i : ℤ) :
    (H R i).obj (Q.obj K) ≅ K.obj.X i := by
  have := K.obj.isIso_iCycles i _ rfl (h _ _)
  have := K.obj.isIso_homologyπ _ i rfl (h _ _)
  exact (DerivedCategory.homologyFunctorFactors C i).app K.obj ≪≫
    (asIso (K.obj.homologyπ i)).symm ≪≫ asIso (K.obj.iCycles i)

lemma coordinates_eval (K : CochainComplex.Plus C) (h : ZeroDifferential R K.obj) (i : ℤ)
    (f : (singlePlus (𝟙_ C) i).obj ⟶ K.obj) :
    evaluate (𝟙_ C) i (DerivedCategory.Q.map f) ≫ (coordinates R K h i).hom =
    (singleObjXSelf (.up ℤ) i (𝟙_ C)).inv ≫ f.f i := by
  unfold coordinates
  simp only [Iso.trans_hom,Iso.app_hom,Iso.symm_hom,asIso_hom,asIso_inv]
  rw [← assoc, ev_map, assoc, assoc, IsIso.hom_inv_id_assoc, cyclesMap_i,
    singleObjCyclesSelfIso_inv_iCycles_assoc]

lemma tensorFlat (S : Descent C) (K L : CochainComplex.Plus C)
    (h : ZeroDifferential R K.obj) (k : ZeroDifferential R L.obj) :
    ZeroDifferential R (S.bounded.obj (K,L)).obj := by
  intro i j
  let v : (S.bounded.obj (K,L)).obj ≅ HomologicalComplex.tensorObj K.obj L.obj :=
    S.total.app (K,L)
  rw [← cancel_mono (v.hom.f j), ← v.hom.comm, zero_comp]
  suffices (HomologicalComplex.tensorObj K.obj L.obj).d i j = 0 by rw [this,comp_zero]
  by_cases hij : (ComplexShape.up ℤ).Rel i j
  · change i+1 = j at hij
    subst j
    apply Sigma.hom_ext
    rintro ⟨⟨a,b⟩,hab⟩
    change ιTensorObj K.obj L.obj a b i hab ≫ _ = _
    rw [ι_diff,h,k]
    simp
  · exact HomologicalComplex.shape _ _ _ hij

open private ι_tensorAll from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaCupFoundation

set_option maxHeartbeats 600000
variable (S : Descent (Coeff R)) (K L : CochainComplex.Plus (Coeff R))
local notation "I" => singlePlus (𝟙_ C)
def simple (i j : ℤ) (f : I i ⟶ K) (g : I j ⟶ L) :
    I (i+j) ⟶ S.bounded.obj (K,L) :=
  ObjectProperty.homMk (insert C i j ≫
    (totalTensor C).map (X := (I i,I j)) (Y := (K,L)) (f,g) ≫ S.total.inv.app (K,L))

lemma simple_rep (i j : ℤ) (f : I i ⟶ K) (g : I j ⟶ L) :
    diagonal R S i j ≫ S.derived.map (X := (generator R i,generator R j))
      (Y := (Q.obj K,Q.obj L)) (Q.map f,Q.map g) ≫ S.comparison.hom.app (K,L) =
    Q.map (simple R S K L i j f g) := by
  have h := S.comparison.hom.naturality (X := (I i,I j)) (Y := (K,L)) (f,g)
  simp only [Functor.comp_map,Functor.prod_map] at h
  unfold diagonal
  dsimp only
  rw [assoc,h,Iso.inv_hom_id_app_assoc,← Q.map_comp]
  apply congrArg Q.map
  apply ObjectProperty.hom_ext
  have hn := S.total.inv.naturality (X := (I i,I j)) (Y := (K,L)) (f,g)
  simp only [ObjectProperty.FullSubcategory.comp_hom,ObjectProperty.homMk_hom,simple,assoc]
  exact congrArg (fun t => Cup.insert C i j ≫ t) hn.symm

lemma simple_f (i j : ℤ) (f : I i ⟶ K) (g : I j ⟶ L) :
    (singleObjXSelf (.up ℤ) (i+j) (𝟙_ C)).inv ≫
      (simple R S K L i j f g).hom.f (i+j) =
    (λ_ (𝟙_ C)).inv ≫
      (((singleObjXSelf (.up ℤ) i (𝟙_ C)).inv ≫ f.hom.f i) ⊗ₘ
       ((singleObjXSelf (.up ℤ) j (𝟙_ C)).inv ≫ g.hom.f j)) ≫
      ιTensorObj K.obj L.obj i j (i+j) rfl ≫ (S.total.inv.app (K,L)).f (i+j) := by
  simp only [simple,ObjectProperty.homMk_hom,comp_f,Cup.insert,mkHomFromSingle_f,assoc,
    Iso.inv_hom_id_assoc]
  erw [reassoc_of% ι_tensorAll f.hom g.hom i j (i+j) rfl, tensorHom_comp_tensorHom_assoc]

lemma vec_eval {X Y : D} {i : ℤ} (f : generator R i ⟶ X) (g : X ⟶ Y) :
    ((H R i).map g).hom (evalPlus R i f) = evalPlus R i (f ≫ g) := by
  unfold evalPlus evaluate
  rw [ObjectProperty.FullSubcategory.comp_hom, Functor.map_comp, ← assoc, ← assoc]
  rfl

lemma value (h : ZeroDifferential R K.obj) (i : ℤ) (f : I i ⟶ K) :
    (coordinates R K h i).hom.hom (evalPlus R i (Q.map f)) =
      ((singleObjXSelf (.up ℤ) i (𝟙_ C)).inv ≫ f.hom.f i).hom (1 : R) := by
  rw [← coordinates_eval R K h i f.hom]
  rfl

def totalIso (n : ℤ) :
    ∐ (fun p : Diag n => K.obj.X p.val.1 ⊗ L.obj.X p.val.2) ≅
      (S.bounded.obj (K,L)).obj.X n :=
  (HomologicalComplex.eval C (.up ℤ) n).mapIso (S.total.app (K,L)).symm

def sumIso (h : ZeroDifferential R K.obj) (k : ZeroDifferential R L.obj) (n : ℤ) :
    ∐ (terms R (Q.obj K) (Q.obj L) n) ≅ (H R n).obj (Q.obj (S.bounded.obj (K,L))) :=
  Sigma.mapIso (f := terms R (Q.obj K) (Q.obj L) n)
    (g := fun p : Diag n => K.obj.X p.val.1 ⊗ L.obj.X p.val.2)
    (fun p => tensorIso (coordinates R K h p.val.1) (coordinates R L k p.val.2)) ≪≫
      totalIso R S K L n ≪≫ (coordinates R _ (tensorFlat R S K L h k) n).symm

open ModuleCat.MonoidalCategory
lemma sumIso_apply (h : ZeroDifferential R K.obj) (k : ZeroDifferential R L.obj)
    (i j : ℤ) (f : I i ⟶ K) (g : I j ⟶ L) :
    (Sigma.ι (terms R (Q.obj K) (Q.obj L) (i+j)) ⟨(i,j),rfl⟩ ≫
      (sumIso R S K L h k (i+j)).hom).hom
      (TensorProduct.tmul R (evalPlus R i (Q.map f)) (evalPlus R j (Q.map g))) =
    evalPlus R (i+j) (Q.map (simple R S K L i j f g)) := by
  let v := coordinates R _ (tensorFlat R S K L h k) (i+j)
  apply (ModuleCat.mono_iff_injective v.hom).mp inferInstance
  rw [value R _ (tensorFlat R S K L h k) _ (simple R S K L i j f g),simple_f]
  simp only [sumIso, Iso.trans_hom, Sigma.ι_mapIso_hom_assoc, tensorIso_hom]
  simp only [ModuleCat.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul,
    ModuleCat.MonoidalCategory.leftUnitor_inv_apply]
  rw [← ModuleCat.comp_apply,show (coordinates R _ (tensorFlat R S K L h k) (i+j)).symm.hom ≫ v.hom = 𝟙 _ from v.inv_hom_id]
  erw [value R K h i f,value R L k j g]
  rfl

lemma transfer {X Y Z A B W : D} (x : X ≅ A) (y : Y ≅ B) (z : Z ≅ W)
    (a : S.derived.obj (X,Y) ⟶ Z) (b : S.derived.obj (A,B) ⟶ W)
    (eq : S.derived.map (X := (X,Y)) (Y := (A,B)) (x.hom,y.hom) ≫ b = a ≫ z.hom)
    (h : Decomposition R S X Y Z a) : Decomposition R S A B W b := by
  obtain ⟨e,he⟩ := h
  refine ⟨fun n => Sigma.mapIso (f := terms R A B n) (g := terms R X Y n)
      (fun p => tensorIso ((H R p.val.1).mapIso x.symm) ((H R p.val.2).mapIso y.symm)) ≪≫
      e n ≪≫ (H R n).mapIso z, ?_⟩
  intro i j f g
  simp only [Iso.trans_hom,Sigma.ι_mapIso_hom_assoc,tensorIso_hom,Functor.mapIso_hom,
    Iso.symm_hom]
  rw [ModuleCat.comp_apply,tensorHom_tmul, ModuleCat.comp_apply, ModuleCat.comp_apply, ← ModuleCat.comp_apply (Sigma.ι _ _) (e _).hom]
  erw [vec_eval, vec_eval, he, vec_eval]
  rw [assoc,assoc,← eq,← S.derived.map_comp_assoc]
  simp only [prod_comp,assoc,Iso.inv_hom_id,comp_id]

lemma represented (i : ℤ) (f : generator R i ⟶ Q.obj K) :
    ∃ g : I i ⟶ K, Q.map g = f := by
  have : Projective (𝟙_ C) := ModuleCat.projective_of_free (Module.Free.chooseBasis R (𝟙_ C))
  obtain ⟨g,hg⟩ := liftMap (𝟙_ C) i (K := K.obj) f.hom
  exact ⟨ObjectProperty.homMk g,ObjectProperty.hom_ext _ hg⟩

lemma onModels (h : ZeroDifferential R K.obj) (k : ZeroDifferential R L.obj) :
    Decomposition R S (Q.obj K) (Q.obj L) (Q.obj (S.bounded.obj (K,L)))
      (S.comparison.hom.app (K,L)) := by
  refine ⟨sumIso R S K L h k,?_⟩
  intro i j f g
  obtain ⟨f,rfl⟩ := represented R K i f
  obtain ⟨g,rfl⟩ := represented R L j g
  rw [simple_rep]
  exact sumIso_apply R S K L h k i j f g

lemma decomposition (X Y Z : D) (a : S.derived.obj (X,Y) ⟶ Z) [IsIso a] :
    Decomposition R S X Y Z a := by
  obtain ⟨K,h,⟨x⟩⟩ := model R X
  obtain ⟨L,k,⟨y⟩⟩ := model R Y
  let z := (S.comparison.app (K,L)).symm ≪≫ S.derived.mapIso (Iso.prod x y) ≪≫ asIso a
  refine transfer R S x y z _ a ?_ (onModels R S K L h k)
  simp only [z,Iso.trans_hom,Iso.symm_hom,Iso.app_inv,Iso.hom_inv_id_app_assoc]
  rfl
end GeoVolumeTwo.Etale.Kunneth

namespace GeoVolumeTwo.ETA08
open private pair_app pulled_app from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaCupFoundation
open Etale.Kunneth
section
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
    {S : C × C ⥤ C} {T : D × D ⥤ D} {U : E × E ⥤ E}
    {B : C ⥤ D} {L : D ⥤ E} {J : C ⥤ E}
    {G : D ⥤ C} {P : E ⥤ D} {H' : E ⥤ C}
    (b : B ⊣ G) (q : L ⊣ P) (d : J ⊣ H')
    (e : B.prod B ⋙ T ≅ S ⋙ B) (m : L.prod L ⋙ U ≅ T ⋙ L)
    (j : H' ≅ P ⋙ G)

def both (T : D × D ⥤ D) {X Y Z W : D} (f : X ⟶ Y) (g : Z ⟶ W) :=
  T.map (X := (X,Z)) (Y := (Y,W)) (f,g)

@[reassoc] lemma both_comp (T : D × D ⥤ D) {X Y Z W V A : D}
    (f : X ⟶ Y) (g : Z ⟶ W) (h : Y ⟶ V) (i : W ⟶ A) :
    both T f g ≫ both T h i = both T (f ≫ h) (g ≫ i) := by
  unfold both
  rw [← T.map_comp]
  rfl

lemma factor (V : C) (K : E) (M : D) (x : L.obj (B.obj V) ⟶ K) :
    b.homEquiv _ _ (q.homEquiv _ _
      (L.map (e.inv.app (V,G.obj M)) ≫ m.inv.app (B.obj V,B.obj (G.obj M)) ≫
        both U x (L.map (b.counit.app M)))) =
    b.homEquiv _ _ (e.inv.app (V,G.obj M) ≫ both T (𝟙 (B.obj V)) (b.counit.app M)) ≫
      G.map (both T (q.homEquiv _ _ x) (𝟙 M) ≫ Projection.map q m K M) := by
  rw [← b.homEquiv_naturality_right, q.homEquiv_naturality_left]
  apply congrArg (b.homEquiv _ _)
  rw [assoc,both_comp_assoc,id_comp]
  erw [comp_id]
  unfold Projection.map
  rw [← q.homEquiv_naturality_left (both T _ _)]
  have h := m.inv.naturality (X := (B.obj V,B.obj (G.obj M))) (Y := (P.obj K,M))
    (q.homEquiv _ _ x,b.counit.app M)
  change L.map (both T _ _) ≫ _ = _ ≫ both U (L.map (q.homEquiv _ _ x))
    (L.map (b.counit.app M)) at h
  rw [← assoc (L.map _), h, assoc]
  change _ = _ ≫ q.homEquiv _ _ (_ ≫ both U _ _ ≫ both U (q.counit.app K) (𝟙 (L.obj M)))
  rw [both_comp,comp_id]
  have hx : L.map (q.homEquiv _ _ x) ≫ q.counit.app K = x :=
    (q.homEquiv _ _).symm_apply_apply x
  rw [hx]
  rfl

lemma exteriorIso {A : Type*} [Category* A] {V : A ⥤ C} {W : A ⥤ E}
    (p : V ⋙ J ⟶ W) (F : A) (M : D)
    (h₁ : IsIso ((pair b e (U := 𝟭 _) (P := B) (𝟙 _) b.counit).app (V.obj F,M)))
    (h₂ : IsIso (Projection.map q m (W.obj F) M)) :
    let r := (conjugateIsoEquiv (b.comp q) d).symm j.symm
    IsIso (q.homEquiv _ _ (r.inv.app (V.obj F) ≫ p.app F)) →
    IsIso ((pair d (viaProjection e m r) p (pulledCounit b r)).app (F,M)) := by
  intro r h₃
  rw [pair_app] at h₁ ⊢
  rw [pulled_app]
  refine @IsIso.of_isIso_comp_right _ _ _ _ _ _ (j.hom.app (U.obj (W.obj F,L.obj M))) inferInstance ?_
  erw [← EtaProjection.conjugateAdj d (b.comp q) j.hom]
  let X := V.obj F
  let Y := G.obj M
  change IsIso ((b.comp q).homEquiv _ _
    (r.inv.app (S.obj (X,Y)) ≫
    (((r.hom.app (S.obj (X,Y)) ≫ L.map (e.inv.app (X,Y))) ≫
      m.inv.app (B.obj X,B.obj Y)) ≫ both U (r.inv.app X) (r.inv.app Y)) ≫
    both U (p.app F) (r.hom.app Y ≫ L.map (b.counit.app M))))
  simp only [assoc,Iso.inv_hom_id_app_assoc,both_comp]
  simp only [Adjunction.comp_homEquiv]
  erw [factor b q e m X (W.obj F) M]
  have h₄ : IsIso (both T (q.homEquiv _ _ (r.inv.app X ≫ p.app F)) (𝟙 M)) :=
    inferInstanceAs (IsIso (T.mapIso (Iso.prod (asIso (q.homEquiv _ _
      (r.inv.app (V.obj F) ≫ p.app F))) (Iso.refl M))).hom)
  change IsIso (b.homEquiv (S.obj (X,G.obj M)) (T.obj (B.obj X,(𝟭 D).obj M)) (e.inv.app (X,G.obj M) ≫ both T (𝟙 (B.obj X)) (b.counit.app M))) at h₁
  infer_instance
end

lemma constantConstructible (X : Scheme.{u}) (R : Type u) [Field R] [Finite R] :
    constructibleMod (𝟙_ (ModSheaf X R)) := by
  refine ⟨1,fun _ => X,fun _ => 𝟙 X,fun _ => inferInstance,
    fun i j h => (h (Subsingleton.elim i j)).elim,?_,?_⟩
  · exact Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ⟨0,x,rfl⟩
  intro j x
  let c : continuousChange.{u} := EtaDerived.systems.1
  let e := (EtaImages.inverseId (c := c) (ModuleCat.{u} R)
    (EtaImages.adjoints (ModuleCat.{u} R) c) X).app (𝟙_ (ModSheaf X R))
  refine ⟨terminalObject X,x,rfl,ModuleCat.of R R,inferInstance,?_⟩
  exact ⟨Functor.isoWhiskerLeft (Over.forget (terminalObject X)).op
    ((sheafToPresheaf X.smallEtaleTopology (ModuleCat.{u} R)).mapIso e.symm)⟩

theorem degreeFormula : Specs.GeoVolumeTwo.ETA08.degreeFormula.{u} := by
  intro R _ S X Y Z a ha
  exact decomposition R S X Y Z a

end GeoVolumeTwo.ETA08

namespace GeoVolumeTwo.Etale.Kunneth
section
variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C]
  [MonoidalPreadditive C] [HasCoproducts.{0} C] (T : Descent C)
  [IsIso (delta C T 0 0)]
variable {i j k l : ℤ}
@[reassoc] lemma expand (f : Cl C i) (g : Cl C j) :
    prodClass T f g ≫ delta C T 0 0 = multiply T f g := by
  unfold prodClass
  erw [assoc,IsIso.inv_hom_id,comp_id]

open Triple
include T in
lemma assocClass (d : left T.derived ≅ right T.derived)
    (hd : Law T.derived (gen C) (delta C T) d)
    (ha : ∀ (a b c : ℤ) (x : Cl C a) (y : Cl C b) (z : Cl C c),
      multiply T (multiply T x y) z ≫ d.hom.app (gen C 0,gen C 0,gen C 0) =
      eqToHom (congrArg (gen C) (add_assoc a b c)) ≫ multiply T x (multiply T y z))
    (f : Cl C i) (g : Cl C j) (h : Cl C k) :
    prodClass T (prodClass T f g) h =
      move (add_assoc i j k) (prodClass T f (prodClass T g h)) := by
  let u := gen C 0
  let δ : u ⟶ T.derived.obj (u,u) := delta C T 0 0
  have hδ : IsIso δ := inferInstanceAs (IsIso (delta C T 0 0))
  let m := T.derived.mapIso (Iso.prod (asIso δ) (Iso.refl u))
  have hm := hd 0 0 0
  simp only [eqToHom_refl,id_comp] at hm
  apply (cancel_mono (δ ≫ m.hom ≫ d.hom.app (u,u,u))).mp
  unfold move
  rw [assoc]
  conv => rhs; arg 2; arg 2; exact hm
  unfold m δ
  simp only [Functor.mapIso_hom, Iso.prod_hom, asIso_hom, Iso.refl_hom]
  erw [expand_assoc,expand_assoc]
  have e := ha i j k f g h
  unfold multiply at *
  rw [assoc, ← T.derived.map_comp_assoc,assoc,← T.derived.map_comp]
  simp only [prod_comp,expand]
  erw [comp_id h,comp_id f]
  rw [assoc] at e
  exact e

lemma commClass (d : T.derived ≅ CategoryTheory.Prod.swap _ _ ⋙ T.derived)
    (hd : ∀ a b, delta C T a b ≫ d.hom.app (gen C a,gen C b) =
      (a*b).negOnePow • (eqToHom (congrArg (gen C) (add_comm a b)) ≫ delta C T b a))
    (f : Cl C i) (g : Cl C j) :
    prodClass T f g = (i*j).negOnePow • move (add_comm i j) (prodClass T g f) := by
  have hu := hd 0 0
  simp only [mul_zero,Int.negOnePow_zero,one_smul,eqToHom_refl,id_comp] at hu
  have hd0 : d.hom.app (gen C 0,gen C 0) = 𝟙 _ :=
    (cancel_epi (delta C T 0 0)).mp (hu.trans (comp_id _).symm)
  apply (cancel_mono (delta C T 0 0)).mp
  unfold move
  rw [expand,Linear.units_smul_comp,assoc,expand,← comp_id (multiply T f g)]
  erw [← hd0]
  unfold multiply
  rw [assoc,d.hom.naturality,← assoc,hd,Linear.units_smul_comp,assoc]
  rfl

lemma signRight (l : Units.left (gen C 0) ⋙ T.derived ≅ 𝟭 _)
    (f : Cl C i) (g : Cl C j) (a : ℤˣ) :
    prodClass T f (a • g) = a • prodClass T f g := by
  have e : T.derived.map (X := (gen C 0,gen C 0)) (Y := (gen C 0,gen C 0))
      (𝟙 _,a • 𝟙 (gen C 0)) = a • 𝟙 _ := by
    apply (cancel_mono (l.hom.app (gen C 0))).mp
    erw [l.hom.naturality (a • 𝟙 (gen C 0)), Functor.id_map, Linear.units_smul_comp,
      Linear.comp_units_smul, comp_id, id_comp]
  unfold prodClass multiply
  rw [← Linear.units_smul_comp,← Linear.comp_units_smul,
    ← comp_id (T.derived.map (X := (gen C i,gen C j)) (Y := (gen C 0,gen C 0)) (f,g)),
    ← Linear.comp_units_smul, ← e, ← T.derived.map_comp]
  simp only [prod_comp,Linear.comp_units_smul]
  erw [comp_id f,comp_id g]
lemma signLeft (l : Units.right (gen C 0) ⋙ T.derived ≅ 𝟭 _)
    (f : Cl C i) (g : Cl C j) (a : ℤˣ) :
    prodClass T (a • f) g = a • prodClass T f g := by
  have e : T.derived.map (X := (gen C 0,gen C 0)) (Y := (gen C 0,gen C 0))
      (a • 𝟙 (gen C 0),𝟙 _) = a • 𝟙 _ := by
    apply (cancel_mono (l.hom.app (gen C 0))).mp
    erw [l.hom.naturality (a • 𝟙 (gen C 0)), Functor.id_map, Linear.units_smul_comp,
      Linear.comp_units_smul, comp_id, id_comp]
  unfold prodClass multiply
  rw [← Linear.units_smul_comp,← Linear.comp_units_smul,
    ← comp_id (T.derived.map (X := (gen C i,gen C j)) (Y := (gen C 0,gen C 0)) (f,g)),
    ← Linear.comp_units_smul, ← e, ← T.derived.map_comp]
  simp only [prod_comp,Linear.comp_units_smul]
  erw [comp_id f,comp_id g]

def times (x y : Σ i, Cl C i) : Σ i, Cl C i :=
  ⟨x.1+y.1,prodClass T x.2 y.2⟩
def scale (a : ℤˣ) (x : Σ i, Cl C i) : Σ i, Cl C i := ⟨x.1,a • x.2⟩
lemma sigma_move (h : i = j) (x : Cl C j) :
    (⟨i,move h x⟩ : Σ n, Cl C n) = ⟨j,x⟩ := by
  subst j
  simp [move]
lemma of_sigma (h : i = j) (x : Cl C i) (y : Cl C j)
    (e : (⟨i,x⟩ : Σ n, Cl C n) = ⟨j,y⟩) : x = move h y := by
  subst j
  simpa [move] using (Sigma.mk.inj e).2

variable
    [∀ M : C, PreservesColimitsOfSize.{0,0} (tensorLeft M)]
    [∀ M : C, PreservesColimitsOfSize.{0,0} (tensorRight M)]
lemma interchange [BraidedCategory C]
    (left : Units.left (gen C 0) ⋙ T.derived ≅ 𝟭 _) (right : Units.right (gen C 0) ⋙ T.derived ≅ 𝟭 _)
    (asoc : Triple.Result.{u} C T)
    (f : Cl C i) (g : Cl C j) (x : Cl C k) (y : Cl C l) :
    prodClass T (prodClass T f g) (prodClass T x y) =
    (j*k).negOnePow • move (by omega : i+j+(k+l)=i+k+(j+l))
      (prodClass T (prodClass T f x) (prodClass T g y)) := by
  obtain ⟨_,d,_,_,hd,ha,_⟩ := asoc
  obtain ⟨_,_,b,_,_,_,hb⟩ := GeoVolumeTwo.EtaCup.derivedSwap C T
  have assocS : ∀ a b c, times T (times T a b) c = times T a (times T b c) := by
    rintro ⟨a,u⟩ ⟨b,v⟩ ⟨c,w⟩
    simp only [times,assocClass T d hd (fun i j k => ha i j k _ _ _) u v w]
    exact sigma_move _ _
  have sl : ∀ (a : ℤˣ) u v, times T (scale a u) v = scale a (times T u v) := by
    rintro a ⟨i,u⟩ ⟨j,v⟩
    simp only [times,scale,signLeft T right]
  have sr : ∀ (a : ℤˣ) u v, times T u (scale a v) = scale a (times T u v) := by
    rintro a ⟨i,u⟩ ⟨j,v⟩
    simp only [times,scale,signRight T left]
  have sw : times T ⟨j,g⟩ ⟨k,x⟩ = scale (j*k).negOnePow (times T ⟨k,x⟩ ⟨j,g⟩) := by
    simp only [times,scale,commClass T b hb g x]
    exact congrArg (scale (j*k).negOnePow) (sigma_move (add_comm j k) (prodClass T x g))
  rw [move,← Linear.comp_units_smul]
  apply of_sigma (by omega : i+j+(k+l)=i+k+(j+l))
  change times T (times T ⟨i,f⟩ ⟨j,g⟩) (times T ⟨k,x⟩ ⟨l,y⟩) =
    scale (j*k).negOnePow (times T (times T ⟨i,f⟩ ⟨k,x⟩) (times T ⟨j,g⟩ ⟨l,y⟩))
  rw [assocS,← assocS ⟨j,g⟩,sw,sl,sr,assocS ⟨k,x⟩,assocS ⟨i,f⟩]
end

section
variable {C E : Type*} [Category* C] [Abelian C] [MonoidalCategory C]
  [MonoidalPreadditive C] [HasCoproducts.{0} C]
  [Category* E] [Abelian E] [MonoidalCategory E]
  [MonoidalPreadditive E] [HasCoproducts.{0} E]
  (T : Descent C) (U : Descent E)
  (P : DerivedCategory.Plus C ⥤ DerivedCategory.Plus E)
  (w : ∀ i, gen E i ≅ P.obj (gen C i))
  (m : P.prod P ⋙ U.derived ≅ T.derived ⋙ P)

def pullCl {i : ℤ} (f : Cl C i) : Cl E i :=
  (w i).hom ≫ P.map f ≫ (w 0).inv

def PreservesDelta : Prop := ∀ i j,
  delta E U i j ≫ U.derived.map (X := (gen E i,gen E j))
    (Y := (P.obj (gen C i),P.obj (gen C j)))
    ((w i).hom,(w j).hom) ≫ m.hom.app (gen C i,gen C j) =
    (w (i+j)).hom ≫ P.map (delta C T i j)

lemma pull_prod [IsIso (delta C T 0 0)] [IsIso (delta E U 0 0)]
    (h : PreservesDelta T U P w m) {i j : ℤ} (f : Cl C i) (g : Cl C j) :
    pullCl P w (prodClass T f g) = prodClass U (pullCl P w f) (pullCl P w g) := by
  let e := U.derived.mapIso (Iso.prod (w 0) (w 0))
  apply (cancel_mono (delta E U 0 0 ≫ e.hom ≫ m.hom.app (gen C 0,gen C 0))).mp
  rw [expand_assoc]
  conv => lhs; arg 2; exact h 0 0
  unfold pullCl
  simp only [assoc]
  erw [Iso.inv_hom_id_assoc,← P.map_comp,expand]
  unfold e multiply
  simp only [Functor.mapIso_hom,Iso.prod_hom,asIso_hom,P.map_comp]
  rw [assoc,← U.derived.map_comp_assoc]
  simp only [prod_comp,assoc,Iso.inv_hom_id]
  erw [comp_id,comp_id]
  have hn := m.hom.naturality (X := (gen C i,gen C j)) (Y := (gen C 0,gen C 0)) (f,g)
  simp only [Functor.comp_map,Functor.prod_map] at hn
  rw [← reassoc_of% (h i j),← hn, ← U.derived.map_comp_assoc]
  rfl
end
end GeoVolumeTwo.Etale.Kunneth

namespace GeoVolumeTwo.Etale.Kunneth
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

open private GeoVolumeTwo.EtaCup.pulled_app from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaCupFoundation
lemma transpose_pull (h : Aligned R x z l w) (f : Cl C i) :
    transpose R d z (fromCl R a x f ≫ d.homEquiv _ _ ((pulledCounit a l).app (gen C 0))) =
      (w i).hom ≫ P.map f := by
  unfold transpose fromCl
  rw [d.homEquiv_naturality_left_symm,Equiv.symm_apply_apply,GeoVolumeTwo.EtaCup.pulled_app]
  have hn := l.hom.naturality (a.homEquiv _ _ ((x i).inv ≫ f))
  simp only [Functor.comp_map] at hn
  rw [← assoc _ (l.hom.app _),hn,assoc,reassoc_of% (h i),← P.map_comp,← P.map_comp]
  have he : A.map (a.homEquiv _ _ ((x i).inv ≫ f)) ≫ a.counit.app _ = (x i).inv ≫ f :=
    (a.homEquiv _ _).symm_apply_apply _
  rw [he,Iso.hom_inv_id_assoc]

lemma exterior_eq [IsIso (delta E V 0 0)]
    (hv : Compatible V R S v z) (hp : Aligned R x z l w) (hq : Aligned R y z r t)
    (f : Cl C i) (g : Cl D j) :
    exteriorCl R S V a b d x y z l r w t v f g =
      prodClass V (pullCl P w f) (pullCl L t g) := by
  have he := (GeoVolumeTwo.EtaCup.afterPullback R S V d v
    (pulledCounit a l) (pulledCounit b r)).2.2 i j _ _ (fromCl R a x f) (fromCl R b y g)
  unfold exteriorCl
  rw [he,GeoVolumeTwo.EtaCup.Classes.transpose_mul V R S d v z hv,
    transpose_pull R a d x z l w hp,transpose_pull R b d y z r t hq]
  unfold prodClass multiply pullCl
  rw [assoc,← V.derived.map_comp_assoc,assoc]
  simp only [prod_comp,assoc]

lemma compatibleVia
    (e : B.prod B ⋙ U.derived ≅ S.derived ⋙ B)
    (m : L.prod L ⋙ V.derived ≅ U.derived ⋙ L)
    (he : Compatible U R S e y) (hm : PreservesDelta U V L t m)
    (hr : Aligned R y z r t) :
    Compatible V R S (viaProjection e m r) z := by
  intro i j
  have hn := m.hom.naturality (X := (gen D i,gen D j))
    (Y := (B.obj (generator R i),B.obj (generator R j))) ((y i).hom,(y j).hom)
  have rn := r.hom.naturality (diagonal R S i j)
  simp only [Functor.comp_map,Functor.prod_map] at hn rn
  apply (cancel_mono (r.hom.app (S.derived.obj (generator R i,generator R j)))).mp
  let a := generator R i
  let b := generator R j
  change (delta E V i j ≫ V.derived.map (X := (gen E i,gen E j)) (Y := (J.obj a,J.obj b))
    ((z i).hom,(z j).hom) ≫ V.derived.map (X := (J.obj a,J.obj b))
    (Y := (L.obj (B.obj a),L.obj (B.obj b))) (r.hom.app a,r.hom.app b) ≫
    m.hom.app (B.obj a,B.obj b) ≫ L.map (e.hom.app (a,b)) ≫
    r.inv.app (S.derived.obj (a,b))) ≫ r.hom.app _ = _
  simp only [assoc,Iso.inv_hom_id_app,rn]
  have eq : V.derived.map (X := (gen E i,gen E j)) (Y := (J.obj a,J.obj b))
      ((z i).hom,(z j).hom) ≫ V.derived.map (X := (J.obj a,J.obj b))
      (Y := (L.obj (B.obj a),L.obj (B.obj b))) (r.hom.app a,r.hom.app b) =
      V.derived.map (X := (gen E i,gen E j)) (Y := (L.obj (gen D i),L.obj (gen D j)))
        ((t i).hom,(t j).hom) ≫ V.derived.map (X := (L.obj (gen D i),L.obj (gen D j)))
          (Y := (L.obj (B.obj a),L.obj (B.obj b))) (L.map (y i).hom,L.map (y j).hom) := by
    rw [← V.derived.map_comp,← V.derived.map_comp]
    exact congrArg (fun f => V.derived.map (X := (gen E i,gen E j))
      (Y := (L.obj (B.obj a),L.obj (B.obj b))) f) (Prod.ext (hr i) (hr j))
  erw [comp_id,reassoc_of% eq,reassoc_of% hn,reassoc_of% (hm i j),
    ← L.map_comp,← L.map_comp,he,L.map_comp,reassoc_of% (hr (i+j))]

lemma calcSign [IsIso (delta C T 0 0)] [IsIso (delta D U 0 0)] [IsIso (delta E V 0 0)]
    (m : P.prod P ⋙ V.derived ≅ T.derived ⋙ P)
    (m' : L.prod L ⋙ V.derived ≅ U.derived ⋙ L)
    (h : PreservesDelta T V P w m) (h' : PreservesDelta U V L t m')
    (hv : Compatible V R S v z) (hp : Aligned R x z l w) (hq : Aligned R y z r t)
    (hi : ∀ {i j k n : ℤ} (f : Cl E i) (g : Cl E j) (h : Cl E k) (u : Cl E n),
      prodClass V (prodClass V f g) (prodClass V h u) =
      (j*k).negOnePow • move (by omega : i+j+(k+n)=i+k+(j+n))
        (prodClass V (prodClass V f h) (prodClass V g u))) :
    SignedExterior R S T U V a b d x y z l r w t v := by
  intro i j k n f g h₁ h₂
  simp only [exterior_eq R S V a b d x y z l r w t v hv hp hq,
    pull_prod T V P w m h,pull_prod U V L t m' h']
  exact hi _ _ _ _
end
end GeoVolumeTwo.Etale.Kunneth

namespace GeoVolumeTwo.ETA08
open GeoVolumeTwo.Etale.Kunneth
open GeoVolumeTwo.EtaCup Functor.Monoidal Functor.LaxMonoidal Functor.OplaxMonoidal
open private GeoVolumeTwo.EtaCup.Pull.presheafPullMonoidal GeoVolumeTwo.EtaCup.Pull.pre from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaCupFoundation
section
variable (R : Type u) [Field R] {X Z : Scheme.{u}} (p : Z ⟶ X)
    (c : continuousChange.{u})
    (a : inverseImage (ModuleCat.{u} R) p ⊣ direct (ModuleCat.{u} R) c p)
local notation "V" => Coeff R
local notation "F" => inverseImage V p
local notation "I" => presheafToSheaf X.smallEtaleTopology V
local notation "J" => presheafToSheaf Z.smallEtaleTopology V
local notation "A" => sheafificationAdjunction X.smallEtaleTopology V
local notation "B" => sheafificationAdjunction Z.smallEtaleTopology V
local notation "P" => Functor.obj (Functor.whiskeringLeft _ _ V) (Functor.op (change p))
local notation "L" => Adjunction.comp A a
lemma unitPresheaf :
    letI := Pull.inverseMonoidal R c p a
    (L).homEquiv _ _ (η F) =
      (P).map ((B).unit.app (𝟙_ (Z.Etaleᵒᵖ ⥤ V))) := by
  let iF := Pull.inverseMonoidal R c p a
  let t : (𝟙_ (X.Etaleᵒᵖ ⥤ V)) ⟶ (P).obj ((𝟙_ (ModSheaf Z R)).obj) :=
    𝟙 _ ≫ (P).map ((B).homEquiv _ _ (𝟙 (𝟙_ (ModSheaf Z R))))
  have h : η F = (F).map (𝟙 (𝟙_ (ModSheaf X R))) ≫ 𝟙 _ ≫ ((L).homEquiv _ _).symm t := by
    rfl
  erw [h,(F).map_id,id_comp,id_comp,Equiv.apply_symm_apply]
  unfold t
  erw [id_comp,Adjunction.homEquiv_id]
lemma sectionUnit (ht : IsTerminal (terminalObject X)) (hz : IsTerminal (terminalObject Z))
    (t : direct V c p ⋙ sections V X ≅ sections V Z) (hts : OnSections p R c t) :
    letI := Pull.inverseMonoidal R c p a
    (constantSheafAdj X.smallEtaleTopology V ht).unit.app (𝟙_ V) ≫
      (sections V X).map (a.homEquiv _ _ (η F)) =
    (constantSheafAdj Z.smallEtaleTopology V hz).unit.app (𝟙_ V) ≫
      t.inv.app (𝟙_ (ModSheaf Z R)) := by
  obtain ⟨hx,h⟩ := hts
  have he := unitPresheaf R p c a
  let iF := Pull.inverseMonoidal R c p a
  rw [Adjunction.comp_homEquiv] at he
  have ee := NatTrans.congr_app he (Opposite.op (terminalObject X))
  simp only [constantSheafAdj,Adjunction.comp_unit_app,constantPresheafAdj_unit_app,
    id_comp,h]
  have hn := ((B).unit.app (𝟙_ (Z.Etaleᵒᵖ ⥤ V))).naturality
    (hx.from ((change p).obj (terminalObject X))).op
  change 𝟙 _ ≫ _ = _ at hn
  rw [id_comp] at hn
  exact ee.trans hn
end
end GeoVolumeTwo.ETA08


namespace GeoVolumeTwo.ETA08
open Etale.Kunneth EtaCup HomologicalComplex
open private GeoVolumeTwo.EtaCup.adjointComponent from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaCup

section
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [EnoughInjectives C] [EnoughInjectives D] [MonoidalCategory C] [MonoidalCategory D]
  {F : C ⥤ D} {G : D ⥤ C} [F.Additive] [G.Additive]
  (a : F ⊣ G) (b : derive F ⊣ derive G)

lemma unitAt (hb : compatible a b)
    (u : 𝟙_ D ≅ F.obj (𝟙_ C))
    (s : ∀ i, gen D i ≅ (derive F).obj (gen C i))
    (hs : ∃ r : Q ⋙ derive F ≅ F.mapCochainComplexPlus ⋙ Q,
      r.inv = F.rightDerivedFunctorPlusUnit ∧ OnSingles F u.hom r s) (i : ℤ) :
    ∃ v : singlePlus (𝟙_ C) i ⟶ G.mapCochainComplexPlus.obj (singlePlus (𝟙_ D) i),
      (singleObjXSelf (.up ℤ) i (𝟙_ C)).inv ≫ v.hom.f i ≫
        G.map (singleObjXSelf (.up ℤ) i (𝟙_ D)).hom = a.homEquiv _ _ u.inv ∧
      b.homEquiv _ _ (s i).inv = Q.map v ≫ G.rightDerivedFunctorPlusUnit.app (singlePlus (𝟙_ D) i) := by
  obtain ⟨r,hr,hs⟩ := hs
  obtain ⟨σ,hσ,he⟩ := hs i
  refine ⟨(EtaDerived.complexAdj a).homEquiv _ _ σ.inv, ?_, ?_⟩
  · rw [GeoVolumeTwo.EtaCup.adjointComponent]
    have hσ' : σ.hom.hom.f i ≫ σ.inv.hom.f i = 𝟙 _ :=
      congrArg (fun f => f.hom.f i) σ.hom_inv_id
    apply congrArg (a.homEquiv _ _)
    apply (cancel_epi u.hom).mp
    erw [← assoc,← hσ,assoc,← assoc (σ.hom.hom.f i),hσ',
      id_comp (singleObjXSelf (.up ℤ) i (𝟙_ D)).hom,Iso.inv_hom_id,Iso.hom_inv_id]
  · apply (b.homEquiv _ _).symm.injective
    rw [Equiv.symm_apply_apply]
    apply (cancel_epi (s i).hom).mp
    erw [Iso.hom_inv_id,he,hr,assoc,transposeComplex a b hb _ _ σ.inv,← Q.map_comp,
      σ.hom_inv_id,Q.map_id]
    rfl
end

section
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [Abelian C] [Abelian D] [Abelian E]
  [EnoughInjectives C] [EnoughInjectives D] [EnoughInjectives E]
  {F : C ⥤ D} {G : D ⥤ E} {J : C ⥤ E} [F.Additive] [G.Additive] [J.Additive]
  (t : F ⋙ G ≅ J)
lemma repComp {P : E} {M : D} {N : C} {i : ℤ}
    (a : singlePlus P i ⟶ G.mapCochainComplexPlus.obj (singlePlus M i))
    (b : singlePlus M i ⟶ F.mapCochainComplexPlus.obj (singlePlus N i))
    (d : singlePlus P i ⟶ J.mapCochainComplexPlus.obj (singlePlus N i))
    (e : (singleObjXSelf (.up ℤ) i P).inv ≫ a.hom.f i ≫
        G.map (singleObjXSelf (.up ℤ) i M).hom ≫
        G.map ((singleObjXSelf (.up ℤ) i M).inv ≫ b.hom.f i ≫ F.map (singleObjXSelf (.up ℤ) i N).hom) =
      (singleObjXSelf (.up ℤ) i P).inv ≫ d.hom.f i ≫ J.map (singleObjXSelf (.up ℤ) i N).hom ≫ t.inv.app N) :
    (Q.map a ≫ G.rightDerivedFunctorPlusUnit.app (singlePlus M i)) ≫
      (derive G).map (Q.map b ≫ F.rightDerivedFunctorPlusUnit.app (singlePlus N i)) =
    (Q.map d ≫ J.rightDerivedFunctorPlusUnit.app (singlePlus N i)) ≫
      (comparison t).app (Q.obj (singlePlus N i)) := by
  have h : a ≫ G.mapCochainComplexPlus.map b = d ≫ t.inv.mapCochainComplexPlus.app (singlePlus N i) := by
    apply ObjectProperty.hom_ext
    apply from_single_hom_ext
    have hn := t.inv.naturality (singleObjXSelf (.up ℤ) i N).hom
    simp only [Functor.comp_map] at hn
    rw [← G.map_comp,Iso.hom_inv_id_assoc,
      hn] at e
    apply (cancel_epi (singleObjXSelf (.up ℤ) i P).inv).mp
    apply (cancel_mono (G.map (F.map (singleObjXSelf (.up ℤ) i N).hom))).mp
    simp only [ObjectProperty.FullSubcategory.comp_hom,comp_f,assoc]
    erw [G.map_comp] at e
    exact e
  have hn := G.rightDerivedFunctorPlusUnit.naturality b
  simp only [Functor.comp_map] at hn
  rw [assoc,assoc,EtaDerived.comparison_app,(derive G).map_comp,← reassoc_of% hn,
    ← Q.map_comp_assoc,← Q.map_comp_assoc,h]
end

section
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [Abelian C] [Abelian D] [Abelian E]
  [EnoughInjectives C] [EnoughInjectives D] [EnoughInjectives E]
  [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
  {A : C ⥤ D} {P : D ⥤ E} {B : C ⥤ E}
  {G : D ⥤ C} {F : E ⥤ D} {J : E ⥤ C}
  [F.Additive] [G.Additive] [J.Additive] [A.Additive] [B.Additive] [P.Additive]
  (a : A ⊣ G) (p : P ⊣ F) (b : B ⊣ J)
  (a' : derive A ⊣ derive G) (p' : derive P ⊣ derive F) (b' : derive B ⊣ derive J)
  (t : F ⋙ G ≅ J) [IsIso (comparison t)]
lemma align (ha : compatible a a') (hp : compatible p p') (hb : compatible b b')
    (u : 𝟙_ D ≅ A.obj (𝟙_ C)) (v : 𝟙_ E ≅ P.obj (𝟙_ D)) (z : 𝟙_ E ≅ B.obj (𝟙_ C))
    (ht : a.homEquiv _ _ u.inv ≫ G.map (p.homEquiv _ _ v.inv) =
      b.homEquiv _ _ z.inv ≫ t.inv.app (𝟙_ E))
    (s : ∀ i, gen D i ≅ (derive A).obj (gen C i))
    (w : ∀ i, gen E i ≅ (derive P).obj (gen D i))
    (y : ∀ i, gen E i ≅ (derive B).obj (gen C i))
    (hs : ∃ r : Q ⋙ derive A ≅ A.mapCochainComplexPlus ⋙ Q,
      r.inv = A.rightDerivedFunctorPlusUnit ∧ OnSingles A u.hom r s)
    (hw : ∃ r : Q ⋙ derive P ≅ P.mapCochainComplexPlus ⋙ Q,
      r.inv = P.rightDerivedFunctorPlusUnit ∧ OnSingles P v.hom r w)
    (hy : ∃ r : Q ⋙ derive B ≅ B.mapCochainComplexPlus ⋙ Q,
      r.inv = B.rightDerivedFunctorPlusUnit ∧ OnSingles B z.hom r y) (i : ℤ) :
    let r := (conjugateIsoEquiv (a'.comp p') b').symm (asIso (comparison t)).symm
    (y i).hom ≫ r.hom.app (gen C i) = (w i).hom ≫ (derive P).map (s i).hom := by
  intro r
  obtain ⟨x,hx,ex⟩ := unitAt a a' ha u s hs i
  obtain ⟨m,hm,em⟩ := unitAt p p' hp v w hw i
  obtain ⟨k,hk,ek⟩ := unitAt b b' hb z y hy i
  have c : a'.homEquiv _ _ (s i).inv ≫ (derive G).map (p'.homEquiv _ _ (w i).inv) =
      b'.homEquiv _ _ (y i).inv ≫ (comparison t).app (gen E i) := by
    rw [ex,em,ek]
    apply repComp t x m k
    erw [hm,reassoc_of% hx,reassoc_of% hk]
    exact ht
  have er : r.inv.app (gen C i) ≫ (y i).inv = (derive P).map (s i).inv ≫ (w i).inv := by
    apply ((a'.comp p').homEquiv _ _).injective
    change (a'.comp p').homEquiv _ _
      (((conjugateEquiv b' (a'.comp p')).symm (comparison t)).app (gen C i) ≫ (y i).inv) = _
    rw [b'.homEquiv_unit] at c
    rw [Adjunction.homEquiv_unit,Functor.map_comp,← assoc,← unit_conjugateEquiv_symm,assoc,
      ← NatTrans.naturality,← assoc,← c]
    rw [Adjunction.comp_homEquiv]
    change _ = a'.homEquiv _ _ (p'.homEquiv _ _ ((derive P).map (s i).inv ≫ (w i).inv))
    rw [p'.homEquiv_naturality_left,a'.homEquiv_naturality_right]
  rw [← cancel_mono (r.inv.app (gen C i) ≫ (y i).inv),assoc,Iso.hom_inv_id_app_assoc,
    Iso.hom_inv_id,er,assoc,← (derive P).map_comp_assoc,Iso.hom_inv_id,(derive P).map_id,id_comp,Iso.hom_inv_id]
end
end GeoVolumeTwo.ETA08


namespace GeoVolumeTwo.ETA08
open Etale.Kunneth
open EtaProjection.Coherence

open EtaCup
lemma deltaOfUnit {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C]
    [MonoidalPreadditive C] [HasCoproducts.{0} C] (T : Descent C)
    (l : Units.left (gen C 0) ⋙ T.derived ≅ 𝟭 _)
    (h : multiply T (𝟙 (gen C 0)) (𝟙 (gen C 0)) ≫ l.hom.app (gen C 0) =
      eqToHom (congrArg (gen C) (zero_add 0)) ≫ 𝟙 (gen C 0)) : IsIso (delta C T 0 0) := by
  have h' : delta C T 0 0 ≫ l.hom.app (gen C 0) = 𝟙 _ := by
    change (delta C T 0 0 ≫ T.derived.map (𝟙 (gen C 0,gen C 0))) ≫ _ = _ at h
    erw [T.derived.map_id,comp_id,eqToHom_refl,id_comp] at h
    exact h
  have e : delta C T 0 0 = l.inv.app (gen C 0) := (cancel_mono (l.hom.app (gen C 0))).mp (h'.trans (l.inv_hom_id_app _).symm)
  rw [e]
  infer_instance
section
variable (X : Scheme.{u}) (R : Type u) [Field R] [Finite R]
    [MonoidalPreadditive (ModSheaf X R)] [HasCoproducts.{0} (ModSheaf X R)]
    (T : Descent (ModSheaf X R))

lemma deltaIso : IsIso (delta (ModSheaf X R) T 0 0) := by
  have := (EtaCupUnit.sheafPreservation X R).1
  have := (EtaCupUnit.sheafPreservation X R).2
  obtain ⟨l,_,_,hl,_⟩ := EtaCupUnit.unitLaws.{u} T
  exact deltaOfUnit T l (hl 0 _ (𝟙 _))
lemma sheafSign [IsIso (delta (ModSheaf X R) T 0 0)]
    {i j k n : ℤ} (f : Cl (ModSheaf X R) i) (g : Cl (ModSheaf X R) j)
    (h : Cl (ModSheaf X R) k) (u : Cl (ModSheaf X R) n) :
    prodClass T (prodClass T f g) (prodClass T h u) =
      (j*k).negOnePow • move (by omega : i+j+(k+n)=i+k+(j+n))
        (prodClass T (prodClass T f h) (prodClass T g u)) := by
  have := (EtaCupUnit.sheafPreservation X R).1
  have := (EtaCupUnit.sheafPreservation X R).2
  obtain ⟨l,r,_⟩ := EtaCupUnit.unitLaws.{u} T
  have : ∀ M : ModSheaf X R, PreservesColimitsOfSize.{0,0} (tensorLeft M) :=
    fun M => (sheafColimits X R M).1
  have : ∀ M : ModSheaf X R, PreservesColimitsOfSize.{0,0} (tensorRight M) :=
    fun M => (sheafColimits X R M).2
  exact interchange T l r (sheafAssoc X R T) f g h u
end

open private GeoVolumeTwo.EtaCup.Transfer.uIso GeoVolumeTwo.EtaCup.Transfer.transferD from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaCupSigned


section
variable (R : Type u) [Field R] [Finite R]
  [EnoughInjectives (ModuleCat.{u} R)] [∀ W : Scheme.{u}, EnoughInjectives (ModSheaf W R)]
  (c : continuousChange.{u}) (s : System (ModuleCat.{u} R) c)
  {X Z : Scheme.{u}} (p : Z ⟶ X)
  [MonoidalPreadditive (ModSheaf X R)] [HasCoproducts.{0} (ModSheaf X R)]
  [MonoidalPreadditive (ModSheaf Z R)] [HasCoproducts.{0} (ModSheaf Z R)]
  (S : Descent (ModuleCat.{u} R)) (T : Descent (ModSheaf X R)) (U : Descent (ModSheaf Z R))
  [(constantMod X R).Additive] [(constantMod Z R).Additive]
local notation "M" => Coeff R
local notation "A" => derive (constantMod X R)
local notation "D" => derive (constantMod Z R)
lemma leg (a : A ⊣ RGamma M X) (d : D ⊣ RGamma M Z)
    (i : direct M c p ⋙ sections M X ≅ sections M Z) [IsIso (comparison i)]
    (e : (A).prod A ⋙ T.derived ≅ S.derived ⋙ A)
    (v : (D).prod D ⋙ U.derived ≅ S.derived ⋙ D)
    (x : ∀ n, gen (ModSheaf X R) n ≅ (A).obj (generator R n))
    (z : ∀ n, gen (ModSheaf Z R) n ≅ (D).obj (generator R n))
    (hx : Normalized X R S T a e x) (hz : Normalized Z R S U d v z)
    (hi : OnSections p R c i) :
    let l := (conjugateIsoEquiv (a.comp (s.derivedAdj p)) d).symm (asIso (comparison i)).symm
    ∃ w : ∀ n, gen (ModSheaf Z R) n ≅ (s.pull p).obj (gen (ModSheaf X R) n),
      Aligned R x z l w ∧ PreservesDelta T U (s.pull p) w (tensorIso R s p T U) := by
  obtain ⟨⟨ht,ha⟩,⟨rx,hrx,_,sx⟩,_⟩ := hx
  obtain ⟨⟨hu,hd⟩,⟨rz,hrz,_,sz⟩,_⟩ := hz
  let F := inverseImage M p
  have := s.add p
  have : F.IsLeftAdjoint := (s.adj p).isLeftAdjoint
  let : F.Monoidal := Pull.inverseMonoidal R c p (s.adj p)
  have := (s.law p).1
  let r := (asIso F.rightDerivedFunctorPlusUnit).symm
  let w := GeoVolumeTwo.EtaCup.Transfer.uIso F (s.pull p) r
  intro l
  refine ⟨w,?_,GeoVolumeTwo.EtaCup.Transfer.transferD F T U (s.pull p) r⟩
  intro n
  exact align _ _ _ a (s.derivedAdj p) d i ha (s.law p) hd (Iso.refl _)
    (Functor.Monoidal.εIso F) (Iso.refl _) (by
      erw [Iso.refl_inv,Iso.refl_inv,Adjunction.homEquiv_id,Adjunction.homEquiv_id]
      exact sectionUnit R p c (s.adj p) ht hu i hi)
    x w z ⟨rx,hrx,sx⟩ ⟨r,rfl,Transfer.onSingles F (s.pull p) r⟩ ⟨rz,hrz,sz⟩ n
end

open EtaProjection.Coherence
section
variable (R : Type u) [Field R] [Finite R] [∀ W : Scheme.{u}, EnoughInjectives (ModSheaf W R)]
    (c : continuousChange.{u}) (s : System (ModuleCat.{u} R) c)
    {Z Y : Scheme.{u}} (q : Z ⟶ Y) [IsProper q]
    [MonoidalPreadditive (ModSheaf Y R)] [HasCoproducts.{0} (ModSheaf Y R)]
    [MonoidalPreadditive (ModSheaf Z R)] [HasCoproducts.{0} (ModSheaf Z R)]
    (T : Descent (ModSheaf Y R)) (U : Descent (ModSheaf Z R))

open EtaProjection in
/-- Use the projection comparison for the specific monoidal pullback used
in the generator calculation. -/
lemma canonicalProjection {X : Scheme.{u}} (p : Z ⟶ X)
    (F : ModSheaf X R) (G : ModSheaf Y R) (hg : constructibleMod G) :
    IsIso (Projection.map (s.derivedAdj q) (tensorIso R s q T U)
      ((s.pull p).obj (Low.one F)) (Low.one G)) := by
  refine projectionOfFibre R s q T U (tensorIso R s q T U) _ _ ?_
  intro Ω _ _ B y r f h
  refine fibreOfInclusions R s q T U (tensorIso R s q T U) p F G hg h ?_
  obtain ⟨_,_,⟨D⟩⟩ := EtaCup.sheafDescent (Spec (.of Ω)) R
  obtain ⟨_,_,⟨E⟩⟩ := EtaCup.sheafDescent B R
  obtain ⟨ρ,σ,w,unit⟩ := tensorIso_unit R s f D E
  obtain ⟨i⟩ := (pointPulls R s h.w G).1
  refine inclusionsOfCoherence s h T U D E (tensorIso R s q T U) (tensorIso R s y T D)
    (tensorIso R s r U E) (tensorIso R s f D E) ρ σ w unit
    (tensorIso_exchange R s h.w T U D E) G i.symm (exchangeIso R s h.w) ?_
  exact transportedVectors R s f (EtaEmbed.pullConstant f R) w _
end

lemma assemble
    (can : ∀ (R : Type u) [Field R] [Finite R] [∀ W : Scheme.{u}, EnoughInjectives (ModSheaf W R)]
      (c : continuousChange.{u}) (s : System (ModuleCat.{u} R) c)
      {Z Y : Scheme.{u}} (q : Z ⟶ Y) [IsProper q]
      [MonoidalPreadditive (ModSheaf Y R)] [HasCoproducts.{0} (ModSheaf Y R)]
      [MonoidalPreadditive (ModSheaf Z R)] [HasCoproducts.{0} (ModSheaf Z R)]
      (T : Descent (ModSheaf Y R)) (U : Descent (ModSheaf Z R)),
      Projection.TensorPull R s q T U (tensorIso R s q T U) ∧
      ∀ {X : Scheme.{u}} (p : Z ⟶ X) (F : ModSheaf X R) (G : ModSheaf Y R), constructibleMod G →
        IsIso (Projection.map (s.derivedAdj q) (tensorIso R s q T U) ((s.pull p).obj (Low.one F)) (Low.one G)))
    (systems : Specs.GeoVolumeTwo.EtaDerived.systems.{u})
    (vectors : Specs.GeoVolumeTwo.EtaCup.vectorDescent.{u})
    (sheaves : Specs.GeoVolumeTwo.EtaCup.sheafDescent.{u})
    (laws : Specs.GeoVolumeTwo.EtaCup.cupLaws.{u})
    (extCup : Specs.GeoVolumeTwo.EtaCup.exteriorCup.{u})
    (bc : Specs.GeoVolumeTwo.EtaProjection.constantComparison.{u})
    (const : Specs.GeoVolumeTwo.EtaConstantTensor.comparisonIso.{u})
    (after : ∀ {A B D : Type (u+1)} [Category.{u+1} A] [Category.{u+1} B]
      [Category.{u+1} D] [Abelian D] [MonoidalCategory D]
      [MonoidalPreadditive D] [HasCoproducts.{0} D]
      (R : Type u) [Field R] (S : Descent (ModuleCat.{u} R)) (T : Descent D)
      {L : DerivedCategory.Plus (ModuleCat.{u} R) ⥤ DerivedCategory.Plus D}
      {G : DerivedCategory.Plus D ⥤ DerivedCategory.Plus (ModuleCat.{u} R)}
      (b : L ⊣ G) (e : L.prod L ⋙ T.derived ≅ S.derived ⋙ L)
      {U : A ⥤ DerivedCategory.Plus (ModuleCat.{u} R)}
      {V : B ⥤ DerivedCategory.Plus (ModuleCat.{u} R)}
      {P : A ⥤ DerivedCategory.Plus D} {Z : B ⥤ DerivedCategory.Plus D}
      (p : U ⋙ L ⟶ P) (q : V ⋙ L ⟶ Z), AfterPullback R S T b e p q) :
    Specs.GeoVolumeTwo.ETA08.derivedFormula.{u} := by
  intro R _ _ k _ _ X Y Z a _ b _ p q h
  have : IsProper q := MorphismProperty.of_isPullback h (P := @IsProper) inferInstance
  have := QuasiCompact.compactSpace_of_compactSpace b
  have := quasiSeparatedSpace_of_quasiSeparated b
  have inj := systems.2.2.1 R
  let c : continuousChange.{u} := systems.1
  obtain ⟨s⟩ := (systems.2.2.2 c).2 R
  obtain ⟨S⟩ := vectors R
  obtain ⟨mx,hx,⟨D⟩⟩ := sheaves X R
  obtain ⟨my,hy,⟨T⟩⟩ := sheaves Y R
  obtain ⟨mz,hz,⟨U⟩⟩ := sheaves Z R
  obtain ⟨ax,A,ex,tx,_,nx,_⟩ := laws X R S D
  obtain ⟨ay,B,e,ty,_,ny,_⟩ := laws Y R S T
  obtain ⟨az,J,ez,tz,_,nz,_⟩ := laws Z R S U
  obtain ⟨i,j,hi,hj,oi,oj,_⟩ := extCup X Y Z p q R S U c s A B J ez
  let m := tensorIso R s q T U
  obtain ⟨hm,pm⟩ := can R c s q T U
  refine ⟨inferInstance,inj,c,s,mx,hx,my,hy,mz,hz,S,D,T,U,ax,ay,az,A,B,J,i,j,hi,hj,e,m,
    ⟨ex,tx,nx⟩,⟨ty,ny⟩,⟨ez,tz,nz⟩,hm,oi,oj,?_⟩
  intro l r v
  refine ⟨after R S U J v _ _,?_,constantConstructible Y R,?_⟩
  · obtain ⟨w,hw,hp⟩ := leg R c s p S D U A J i ex ez tx tz nx nz oi
    obtain ⟨t,ht,hq⟩ := leg R c s q S T U B J j e ez ty tz ny nz oj
    have hv := compatibleVia R S T U ty tz r t e m ny.2.2 hq ht
    have hd := deltaIso X R D
    have ht' := deltaIso Y R T
    have hu := deltaIso Z R U
    exact ⟨ex,ez,tx,ty,tz,w,t,nx,ny,nz,hv,hw,ht,hd,ht',hu,
      calcSign R S D T U A B J tx ty tz l r w t v (tensorIso R s p D U) m hp hq hv hw ht
        (fun {_ _ _ _} => sheafSign Z R U)⟩
  intro F G hG
  exact exteriorIso B (s.derivedAdj q) J e m (asIso (comparison j))
    (pulledCounit A l) (Low.one F) (Low.one G)
    (const Y R S T B e ty ny _ G) (pm p F G hG) (bc R c s k h A B J i j oi oj F)

theorem derivedFormula : Specs.GeoVolumeTwo.ETA08.derivedFormula.{u} :=
  assemble (fun R _ _ _ c s _ _ q _ _ _ _ _ T U =>
    ⟨tensorIso_spec R s q T U,canonicalProjection R c s q T U⟩)
    EtaDerived.systems EtaCup.vectorDescent EtaCup.sheafDescent EtaCup.cupLaws
    EtaCup.exteriorCup EtaProjection.constantComparison
    EtaConstantTensor.comparisonIso (@EtaCup.afterPullback)
end GeoVolumeTwo.ETA08
