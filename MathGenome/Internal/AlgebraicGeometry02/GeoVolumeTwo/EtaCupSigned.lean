import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaCupFoundation
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaCupSigned

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory GeoVolumeTwo.Etale
universe u
noncomputable section
attribute [local instance] GeoVolumeTwo.Etale.tensorW Sheaf.monoidalCategory Sheaf.symmetricCategory
open private eval_map constMonoidal brNat boundedBr formula compB compD pair_app swapD
  derivedBr mapped comparisonIso comparison_natural ι_comparisonX tensorAll ι_tensorAll
  from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaCupFoundation

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] HasDerivedCategory.standard
open GeoVolumeTwo.Etale.Cup Category DerivedCategory.Plus
open HomologicalComplex hiding eval_map
namespace GeoVolumeTwo.EtaCup
namespace Transfer
open Functor.LaxMonoidal
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalPreadditive C] [MonoidalPreadditive D]
    [HasCoproducts.{0} C] [HasCoproducts.{0} D]
    (F : C ⥤ D) [F.Additive] [F.Monoidal] [PreservesColimitsOfSize.{0,0} F]
local notation "J" c:arg i:arg => Functor.obj (CochainComplex.singleFunctor c i) (𝟙_ c)
private def singleIso (i : ℤ) : (J D i) ≅ (mapped F).obj (J C i) :=
  (single D (.up ℤ) i).mapIso (Functor.Monoidal.εIso F) ≪≫
    (singleMapHomologicalComplex F (.up ℤ) i).symm.app (𝟙_ C)

private lemma single_f (i : ℤ) :
    (singleObjXSelf (.up ℤ) i (𝟙_ D)).inv ≫ (singleIso F i).hom.f i =
      ε F ≫ F.map (singleObjXSelf (.up ℤ) i (𝟙_ C)).inv := by
  unfold singleIso
  simp only [Iso.trans_hom, comp_f, Functor.mapIso_hom, single_map_f_self,
    Iso.app_hom, Iso.symm_hom, singleMapHomologicalComplex_inv_app_self,
    assoc, Iso.inv_hom_id_assoc]
  rfl

private lemma transfer (i j : ℤ) :
    Cup.insert D i j ≫ (tensorAll D).map (X := (J D i,J D j))
      (Y := ((mapped F).obj (J C i),(mapped F).obj (J C j)))
      ((singleIso F i).hom,(singleIso F j).hom) ≫ (comparisonIso F (J C i) (J C j)).hom =
    (singleIso F (i+j)).hom ≫ (mapped F).map (Cup.insert C i j) := by
  apply from_single_hom_ext
  rw [← cancel_epi (singleObjXSelf (.up ℤ) (i+j) (𝟙_ D)).inv, comp_f, comp_f,
    comp_f, ← assoc _ ((singleIso F _).hom.f _), single_f]
  unfold Cup.insert
  rw [mkHomFromSingle_f, assoc, Iso.inv_hom_id_assoc, assoc, assoc, ← assoc (ιTensorObj ..),
    ι_tensorAll, assoc]
  erw [ι_comparisonX]
  erw [tensorHom_comp_tensorHom_assoc, single_f, single_f,
    ← tensorHom_comp_tensorHom_assoc, μ_natural_assoc, ε_tensorHom_comp_μ_assoc,
    leftUnitor_naturality_assoc, Iso.inv_hom_id_assoc]
  simp [mapped, mkHomFromSingle_f]

variable (S : Descent C) (T : Descent D) (L : DerivedCategory.Plus C ⥤ DerivedCategory.Plus D)
    (e : Q ⋙ L ≅ F.mapCochainComplexPlus ⋙ Q)
local notation "A" => Functor.mapCochainComplexPlus F
local notation "B" => Functor.prod A A
private def totalIso : B ⋙ totalTensor D ≅ totalTensor C ⋙ mapped F :=
  NatIso.ofComponents (fun K => comparisonIso F K.1.obj K.2.obj)
    (fun f => comparison_natural F f.1.hom f.2.hom)

private def boundIso : B ⋙ T.bounded ≅ S.bounded ⋙ A :=
  ((CochainComplex.Plus.fullyFaithfulι D).whiskeringRight _).preimageIso
    (Functor.isoWhiskerLeft B T.total ≪≫ totalIso F ≪≫ Functor.isoWhiskerRight S.total.symm (mapped F))

private lemma boundIso_app (X Y : CochainComplex.Plus C) :
    ((boundIso F S T).hom.app (X,Y)).hom =
    T.total.hom.app ((A).obj X,(A).obj Y) ≫ (comparisonIso F X.obj Y.obj).hom ≫
      (mapped F).map (S.total.inv.app (X,Y)) := by
  let H := (CochainComplex.Plus.fullyFaithfulι D).whiskeringRight
    (CochainComplex.Plus C × CochainComplex.Plus C)
  exact NatTrans.congr_app (H.map_preimage (X := B ⋙ T.bounded) (Y := S.bounded ⋙ A)
    (Functor.isoWhiskerLeft B T.total ≪≫ totalIso F ≪≫
      Functor.isoWhiskerRight S.total.symm (mapped F)).hom) (X,Y)

local notation "P" c:arg i:arg => singlePlus (𝟙_ c) i
private def sigma (i : ℤ) : (P D i) ≅ (A).obj (P C i) :=
  (CochainComplex.Plus.fullyFaithfulι D).preimageIso (singleIso F i)

private def ins {E : Type*} [Category* E] [Abelian E] [MonoidalCategory E]
    [MonoidalPreadditive E] [HasCoproducts.{0} E] (U : Descent E) (i j : ℤ) :
    (P E (i+j)) ⟶ U.bounded.obj (P E i,P E j) :=
  ObjectProperty.homMk (Cup.insert E i j ≫ U.total.inv.app (P E i,P E j))

private lemma transferB (i j : ℤ) :
    ins T i j ≫ T.bounded.map (X := (P D i,P D j)) (Y := ((A).obj (P C i),(A).obj (P C j)))
      ((sigma F i).hom,(sigma F j).hom) ≫ (boundIso F S T).hom.app (P C i,P C j) =
    (sigma F (i+j)).hom ≫ (A).map (ins S i j) := by
  apply ObjectProperty.hom_ext
  let f := Prod.mk ((sigma F i).hom) ((sigma F j).hom)
  have hh := T.total.inv.naturality (X := (P D i,P D j))
    (Y := ((A).obj (P C i),(A).obj (P C j))) f
  simp only [Functor.comp_map] at hh
  rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
    ObjectProperty.FullSubcategory.comp_hom, boundIso_app]
  unfold ins
  erw [ObjectProperty.homMk_hom, assoc, ← assoc (T.total.inv.app _), ← hh,
    assoc, Iso.inv_hom_id_app_assoc, ← assoc _ _ ((mapped F).map _)]
  erw [← assoc, transfer F i j]
  simp only [assoc, ← Functor.map_comp]
  rfl

private def liftIso (e : Q ⋙ L ≅ F.mapCochainComplexPlus ⋙ Q) : L.prod L ⋙ T.derived ≅ S.derived ⋙ L := by
  let W := CochainComplex.Plus.quasiIso C
  have : W.ContainsIdentities := by unfold W CochainComplex.Plus.quasiIso; infer_instance
  let JQ : CochainComplex.Plus C × CochainComplex.Plus C ⥤
      DerivedCategory.Plus C × DerivedCategory.Plus C := Q.prod Q
  exact (Localization.fullyFaithfulWhiskeringLeft JQ (W.prod W) _).preimageIso
    (Functor.isoWhiskerRight (NatIso.prod e e) T.derived ≪≫ Functor.isoWhiskerLeft B T.comparison ≪≫
      Functor.isoWhiskerRight (boundIso F S T) Q ≪≫ Functor.isoWhiskerLeft S.bounded e.symm ≪≫
      Functor.isoWhiskerRight S.comparison.symm L)

private lemma lift_app (X Y : CochainComplex.Plus C) :
    (liftIso F S T L e).hom.app (Q.obj X,Q.obj Y) =
    T.derived.map (X := (L.obj (Q.obj X),L.obj (Q.obj Y)))
      (Y := (Q.obj ((A).obj X),Q.obj ((A).obj Y))) (e.hom.app X,e.hom.app Y) ≫
    T.comparison.hom.app ((A).obj X,(A).obj Y) ≫
    Q.map ((boundIso F S T).hom.app (X,Y)) ≫ e.inv.app (S.bounded.obj (X,Y)) ≫
    L.map (S.comparison.inv.app (X,Y)) := by
  let W := CochainComplex.Plus.quasiIso C
  have : W.ContainsIdentities := by unfold W CochainComplex.Plus.quasiIso; infer_instance
  let JQ : CochainComplex.Plus C × CochainComplex.Plus C ⥤
      DerivedCategory.Plus C × DerivedCategory.Plus C := Q.prod Q
  let H := Localization.fullyFaithfulWhiskeringLeft JQ (W.prod W) (DerivedCategory.Plus D)
  exact NatTrans.congr_app (H.map_preimage (X := L.prod L ⋙ T.derived) (Y := S.derived ⋙ L)
    (Functor.isoWhiskerRight (NatIso.prod e e) T.derived ≪≫ Functor.isoWhiskerLeft B T.comparison ≪≫
      Functor.isoWhiskerRight (boundIso F S T) Q ≪≫ Functor.isoWhiskerLeft S.bounded e.symm ≪≫
      Functor.isoWhiskerRight S.comparison.symm L).hom) (X,Y)

private def uIso (e : Q ⋙ L ≅ F.mapCochainComplexPlus ⋙ Q) (i : ℤ) :
    gen D i ≅ L.obj (gen C i) := Q.mapIso (sigma F i) ≪≫ e.symm.app (P C i)

private lemma transferD (i j : ℤ) :
    delta D T i j ≫ T.derived.map (X := (gen D i,gen D j))
      (Y := (L.obj (gen C i),L.obj (gen C j)))
      ((uIso F L e i).hom,(uIso F L e j).hom) ≫ (liftIso F S T L e).hom.app (gen C i,gen C j) =
    (uIso F L e (i+j)).hom ≫ L.map (delta C S i j) := by
  unfold gen delta
  dsimp only
  rw [lift_app, ← T.derived.map_comp_assoc]
  have hh (k : ℤ) : (uIso F L e k).hom ≫ e.hom.app (P C k) = Q.map (sigma F k).hom := by
    simp [uIso]
  let f := Prod.mk ((sigma F i).hom) ((sigma F j).hom)
  have nt := T.comparison.hom.naturality (X := (P D i,P D j))
    (Y := ((A).obj (P C i),(A).obj (P C j))) f
  simp only [Functor.comp_map] at nt
  have hpair : (show (gen D i,gen D j) ⟶ (L.obj (gen C i),L.obj (gen C j)) from
      ((uIso F L e i).hom,(uIso F L e j).hom)) ≫
      (show _ ⟶ (Q.obj ((A).obj (P C i)),Q.obj ((A).obj (P C j))) from
       (e.hom.app (P C i),e.hom.app (P C j))) =
      (Q.prod Q).map (X := (P D i,P D j)) (Y := ((A).obj (P C i),(A).obj (P C j))) f :=
    Prod.ext (hh i) (hh j)
  erw [hpair, assoc, ← assoc (T.derived.map _), nt, assoc, Iso.inv_hom_id_app_assoc,
    ← Q.map_comp_assoc, ← Q.map_comp_assoc, assoc (ins T i j), transferB F S T i j, Q.map_comp]
  have ne := e.inv.naturality (ins S i j)
  simp only [Functor.comp_map] at ne
  erw [assoc, ← assoc _ (e.inv.app _), ne, assoc, ← L.map_comp, ← assoc]
  rfl
end Transfer
namespace Classes
open GeoVolumeTwo.Etale.Cup.Classes
variable {D : Type*} [Category* D] [Abelian D] [MonoidalCategory D]
  [MonoidalPreadditive D] [HasCoproducts.{0} D] (T : Descent D)

variable (R : Type u) [Field R] (S : Descent (ModuleCat.{u} R))
    {L : DerivedCategory.Plus (ModuleCat.{u} R) ⥤ DerivedCategory.Plus D}
    {G : DerivedCategory.Plus D ⥤ DerivedCategory.Plus (ModuleCat.{u} R)}
    (b : L ⊣ G) (e : L.prod L ⋙ T.derived ≅ S.derived ⋙ L)
    (s : ∀ i, gen D i ≅ L.obj (generator R i))

lemma transpose_mul (h : Compatible T R S e s) {i j : ℤ} {K M : DerivedCategory.Plus D}
    (f : generator R i ⟶ G.obj K) (g : generator R j ⟶ G.obj M) :
    transpose R b s (cupHom R S (pair b e b.counit b.counit) i j f g) =
      multiply T (transpose R b s f) (transpose R b s g) := by
  unfold transpose cupHom multiply
  erw [pair_app, b.homEquiv_naturality_left_symm, b.homEquiv_naturality_left_symm,
    Equiv.symm_apply_apply, ← assoc, ← h, assoc (delta D T i j), assoc (T.derived.map _)]
  have n := e.inv.naturality (X := (generator R i,generator R j))
    (Y := (G.obj K,G.obj M)) (f,g)
  simp only [Functor.comp_map] at n
  erw [← assoc (L.map _), n, assoc (e.inv.app _), Iso.hom_inv_id_app_assoc,
    ← T.derived.map_comp (X := (L.obj (generator R i),L.obj (generator R j))), ← T.derived.map_comp]
  simp only [Adjunction.homEquiv_counit]
  rfl

lemma swap_mul [BraidedCategory D] {i j : ℤ} {K M : DerivedCategory.Plus D}
    (f : gen D i ⟶ K) (g : gen D j ⟶ M) :
    multiply T f g ≫ (derivedBr D T).hom.app (K,M) =
      (i*j).negOnePow • (eqToHom (congrArg (gen D) (add_comm i j)) ≫ multiply T g f) := by
  unfold multiply
  rw [assoc, (derivedBr D T).hom.naturality, ← assoc, swapD, Linear.units_smul_comp, assoc]
  rfl

lemma transpose_inj {i : ℤ} {K : DerivedCategory.Plus D} :
    Function.Injective (transpose R b s (K := K) (i := i)) := by
  intro f g h
  exact (b.homEquiv _ _).symm.injective ((cancel_epi (s i).hom).mp h)

lemma transpose_cast (n m : ℤ) (h : n = m) {K : DerivedCategory.Plus D}
    (f : generator R m ⟶ G.obj K) :
    transpose R b s (eqToHom (congrArg (generator R) h) ≫ f) =
      eqToHom (congrArg (gen D) h) ≫ transpose R b s f := by
  subst m
  simp

lemma transpose_sign [L.Additive] {i : ℤ} {K : DerivedCategory.Plus D}
    (z : ℤˣ) (f : generator R i ⟶ G.obj K) :
    transpose R b s (z • f) = z • transpose R b s f := by
  unfold transpose
  rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit,
    Functor.map_units_smul, Linear.units_smul_comp, Linear.comp_units_smul]

lemma transpose_map {i : ℤ} {K M : DerivedCategory.Plus D} (f : generator R i ⟶ G.obj K)
    (g : K ⟶ M) :
    transpose R b s (f ≫ G.map g) = transpose R b s f ≫ g := by
  unfold transpose
  rw [b.homEquiv_naturality_right_symm, assoc]

lemma signed [L.Additive] [BraidedCategory D] (h : Compatible T R S e s)
    {i j : ℤ} {K M : DerivedCategory.Plus D}
    (f : generator R i ⟶ G.obj K) (g : generator R j ⟶ G.obj M) :
    cupHom R S (pair b e b.counit b.counit) i j f g ≫ G.map ((derivedBr D T).hom.app (K,M)) =
      (i*j).negOnePow • (eqToHom (congrArg (generator R) (add_comm i j)) ≫
        cupHom R S (pair b e b.counit b.counit) j i g f) := by
  apply transpose_inj R b s
  rw [transpose_map, transpose_sign, transpose_cast _ _ _ _ _ (add_comm i j), transpose_mul _ _ _ _ _ _ h,
    transpose_mul _ _ _ _ _ _ h, swap_mul]

lemma eval_sign (i : ℤ) {K : DerivedCategory.Plus (ModuleCat.{u} R)}
    (z : ℤˣ) (f : generator R i ⟶ K) :
    evalPlus R i (z • f) = z • evalPlus R i f := by
  unfold evalPlus evaluate
  rw [show (z • f).hom = z • f.hom from rfl]
  rw [Functor.map_units_smul, Linear.comp_units_smul, Linear.comp_units_smul]
  rfl

lemma recast_eval {n m : ℤ} (h : m = n) {K : DerivedCategory.Plus (ModuleCat.{u} R)}
    (f : generator R n ⟶ K) :
    recast R h (K := K) (evalPlus R n f) =
      evalPlus R m (eqToHom (congrArg (generator R) h) ≫ f) := by
  subst m
  simp [recast]

lemma signedH [L.Additive] [BraidedCategory D] (h : Compatible T R S e s) :
    Signed T R S b e (derivedBr D T) := by
  intro i j K M f g
  rw [eval_map, signed T R S b e s h, eval_sign, recast_eval]
end Classes
open GeoVolumeTwo.Etale.Derived GeoVolumeTwo.Etale.Cup.Classes

theorem globalSigned : Specs.GeoVolumeTwo.EtaCup.globalSigned.{u} := by
  intro X R _ _ _ _ _ _ S T

  let L := constantMod X R
  let a : L ⊣ sections (ModuleCat.{u} R) X :=
    constantSheafAdj X.smallEtaleTopology (ModuleCat.{u} R) (topTerminal X)
  have left : L.IsLeftAdjoint := a.isLeftAdjoint
  have lim : PreservesFiniteLimits L := by
    unfold L constantMod constantSheaf
    infer_instance
  have add := EtaDerived.additiveLex L
  let : L.Monoidal := by
    letI := constMonoidal X.Etaleᵒᵖ (ModuleCat.{u} R)
    unfold L constantMod constantSheaf
    infer_instance
  obtain ⟨b,hb⟩ := EtaDerived.liftAdj a
  have := hb.1
  let r := (asIso L.rightDerivedFunctorPlusUnit).symm
  let e := Transfer.liftIso L S T (derive L) r
  let s := Transfer.uIso L (derive L) r
  have h : Compatible T R S e s := Transfer.transferD L S T (derive L) r
  refine ⟨add, a, b, hb, e, s, derivedBr _ T, h,
    ⟨brNat _, boundedBr _ T, fun X Y => formula _ X.obj Y.obj,
      compB _ T, compD _ T, swapD _ T⟩, ?_, Classes.signedH T R S b e s h⟩
  exact fun _ _ _ _ => Classes.transpose_mul T R S b e s h
end GeoVolumeTwo.EtaCup
end
