import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaCupFoundation
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaCupAssoc
import Batteries.Tactic.OpenPrivate
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory GeoVolumeTwo.Etale
universe u
noncomputable section
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] HasDerivedCategory.standard GeoVolumeTwo.Etale.tensorW Sheaf.monoidalCategory Sheaf.symmetricCategory
namespace GeoVolumeTwo.EtaCup
open GeoVolumeTwo.Etale.Cup Triple Cup.Classes Category DerivedCategory.Plus
open private ι_tensorAll move eval_map from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaCupFoundation

private theorem preserve {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D] [HasColimitsOfSize.{0,0} C]
    {I : Type*} (F : I → C ⥤ D) (h : JointlyReflectIsomorphisms F)
    [∀ i, (F i).Monoidal] [∀ i, PreservesColimitsOfSize.{0,0} (F i)]
    [∀ A : D, PreservesColimitsOfSize.{0,0} (tensorLeft A)] (M : C) :
    PreservesColimitsOfSize.{0,0} (tensorLeft M) := by
  refine ⟨fun {J} [_] => ⟨fun {K} => ⟨fun {c} hc => ⟨h.jointlyReflectsColimit fun i => ?_⟩⟩⟩⟩
  have : PreservesColimitsOfSize.{0,0} (tensorLeft M ⋙ F i) :=
    preservesColimits_of_natIso (Functor.Monoidal.commTensorLeft (F i) M)
  exact isColimitOfPreserves (tensorLeft M ⋙ F i) hc

theorem sheafColimits : Specs.GeoVolumeTwo.EtaCupAssoc.sheafColimits.{u} := by
  intro X R _ _ M
  have h := (Scheme.isConservativeFamilyOfPoints_pointSmallEtale' X).jointlyReflectIsomorphisms
    (ModuleCat.{u} R)
  have : HasColimitsOfSize.{0,0} (ModSheaf X R) := ⟨fun {J} [_] =>
    ⟨fun G => HasColimit.mk ⟨Sheaf.sheafifyCocone (colimit.cocone (G ⋙ sheafToPresheaf _ _)),
      Sheaf.isColimitSheafifyCocone _ (colimit.isColimit _)⟩⟩⟩
  have l := preserve _ h M
  exact ⟨l, preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight M)⟩

namespace Assoc
section
variable {A B : Type*} [Category* A] [Category* B] {P : A × A ⥤ A}
  {U : B × B ⥤ B} {F : A ⥤ B} (e : F.prod F ⋙ U ≅ P ⋙ F)
  (X : ℤ → A) (δ : ∀ i j, X (i+j) ⟶ P.obj (X i,X j))

def push (i j : ℤ) : F.obj (X (i+j)) ⟶ U.obj (F.obj (X i),F.obj (X j)) :=
  F.map (δ i j) ≫ e.inv.app (X i,X j)

abbrev m {V : Type*} [Category* V] (T : V × V ⥤ V) {K L M N : V}
    (f : K ⟶ L) (g : M ⟶ N) := T.map (X := (K,M)) (Y := (L,N)) (f,g)

@[reassoc] lemma ml (i j k : ℤ) :
    push e X δ (i+j) k ≫ m U (push e X δ i j) (𝟙 (F.obj (X k))) ≫
      (cmpL e).hom.app (X i,X j,X k) =
    F.map (δ (i+j) k ≫ m P (δ i j) (𝟙 (X k))) := by
  change _ ≫ _ ≫ (m U (e.hom.app (X i,X j)) (𝟙 (F.obj (X k))) ≫ e.hom.app (P.obj (X i,X j),X k)) = _
  unfold m push
  rw [← U.map_comp_assoc]
  simp only [prod_comp, assoc, Iso.inv_hom_id_app, comp_id, Functor.map_comp]
  have n := e.hom.naturality (X := (X (i+j),X k)) (Y := (P.obj (X i,X j),X k)) (δ i j,𝟙 _)
  simp only [Functor.comp_map, Functor.prod_map, F.map_id] at n
  erw [comp_id (F.map _), n, Iso.inv_hom_id_app_assoc]

lemma mr (i j k : ℤ) :
    push e X δ i (j+k) ≫ m U (𝟙 (F.obj (X i))) (push e X δ j k) ≫
      (cmpR e).hom.app (X i,X j,X k) =
    F.map (δ i (j+k) ≫ m P (𝟙 (X i)) (δ j k)) := by
  change _ ≫ _ ≫ (m U (𝟙 (F.obj (X i))) (e.hom.app (X j,X k)) ≫ e.hom.app (X i,P.obj (X j,X k))) = _
  unfold m push
  rw [← U.map_comp_assoc]
  simp only [prod_comp, assoc, Iso.inv_hom_id_app, comp_id, Functor.map_comp]
  have n := e.hom.naturality (X := (X i,X (j+k))) (Y := (X i,P.obj (X j,X k))) (𝟙 _,δ j k)
  simp only [Functor.comp_map, Functor.prod_map, F.map_id] at n
  erw [comp_id (F.map _), n, Iso.inv_hom_id_app_assoc]
/-- After postcomposing with the right comparison, the two composites
are images of the original ones. This works in either direction for a faithful functor. -/
lemma transport (a : left P ≅ right P) (d : left U ≅ right U)
    (sq : ∀ x y z, (cmpL e).hom.app (x,y,z) ≫ F.map (a.hom.app (x,y,z)) =
      d.hom.app (F.obj x,F.obj y,F.obj z) ≫ (cmpR e).hom.app (x,y,z)) :
    Law U (fun i => F.obj (X i)) (push e X δ) d ↔ ∀ i j k,
    F.map (δ (i+j) k ≫ m P (δ i j) (𝟙 (X k)) ≫ a.hom.app (X i,X j,X k)) =
    F.map (eqToHom (congrArg X (add_assoc i j k)) ≫ δ i (j+k) ≫ m P (𝟙 (X i)) (δ j k)) := by
  unfold Law
  refine forall_congr' fun i => forall_congr' fun j => forall_congr' fun k => ?_
  have cast (n m : ℤ) (h : n = m) :
      eqToHom (congrArg (fun i => F.obj (X i)) h) = F.map (eqToHom (congrArg X h)) := by
    subst m
    simp
  rw [← cancel_mono ((cmpR e).hom.app (X i,X j,X k))]
  simp only [assoc]
  erw [← sq, ml_assoc e X δ i j k,
    mr e X δ i j k, cast _ _ (add_assoc i j k), ← F.map_comp, ← F.map_comp, assoc]
end
variable (C : Type*) [Category* C] [Abelian C] [MonoidalCategory C]
  [MonoidalPreadditive C] [HasCoproducts.{0} C]
  [∀ M : C, PreservesColimitsOfSize.{0,0} (tensorLeft M)]
  [∀ M : C, PreservesColimitsOfSize.{0,0} (tensorRight M)]
open HomologicalComplex hiding eval_map

lemma all_map {K L M N : CochainComplex C ℤ} (f : K ⟶ L) (g : M ⟶ N) :
    m (allTensor C) f g = f ⊗ₘ g := by
  change (f ▷ M ≫ L ◁ g) = _
  rw [tensorHom_def]

def chain : left (allTensor C) ≅ right (allTensor C) :=
  NatIso.ofComponents (fun X => HomologicalComplex.associator X.1 X.2.1 X.2.2) (by
    rintro ⟨X,Y,Z⟩ ⟨A,B,D⟩ ⟨f,g,h⟩
    change m (allTensor C) (m (allTensor C) f g) h ≫ _ =
      _ ≫ m (allTensor C) f (m (allTensor C) g h)
    rw [all_map, all_map, all_map, all_map]
    exact associator_naturality f g h)

lemma formula (X Y Z : CochainComplex C ℤ) (i j k : ℤ) :
    (ιTensorObj X Y i j (i+j) rfl ▷ Z.X k ≫
      ιTensorObj (HomologicalComplex.tensorObj X Y) Z (i+j) k (i+j+k) rfl) ≫
        (HomologicalComplex.associator X Y Z).hom.f (i+j+k) =
    (α_ (X.X i) (Y.X j) (Z.X k)).hom ≫ X.X i ◁ ιTensorObj Y Z j k (j+k) rfl ≫
      ιTensorObj X (HomologicalComplex.tensorObj Y Z) i (j+k) (i+j+k) (add_assoc i j k).symm := by
  have t := ι_mapBifunctorAssociatorX_hom (curriedAssociatorNatIso C) X Y Z
    (.up ℤ) (.up ℤ) (.up ℤ) i j k (i+j+k) rfl
  rw [mapBifunctor₁₂.ι_eq _ _ X Y Z (.up ℤ) (.up ℤ) i j k (i+j) (i+j+k) rfl rfl,
      mapBifunctor₂₃.ι_eq _ _ X Y Z (.up ℤ) (.up ℤ) (.up ℤ) i j k (j+k) (i+j+k) rfl (add_assoc i j k).symm] at t
  exact t

local notation "G" i => Functor.obj (CochainComplex.singleFunctor C i) (𝟙_ C)
local notation "v" i => Iso.inv (singleObjXSelf (ComplexShape.up ℤ) i (𝟙_ C))

/-- On the single nonzero degree the two inclusions agree by the triangle identity. -/
lemma chainLaw : Law (allTensor C) (fun i => G i) (Cup.insert C) (chain C) := by
  intro i j k
  apply from_single_hom_ext
  have w := move C (i+j+k) (i+(j+k)) (add_assoc i j k) (Cup.insert C i (j+k))
    (fun n hn => (λ_ (𝟙_ C)).inv ≫ ((v i) ⊗ₘ (v (j+k))) ≫
      ιTensorObj (G i) (G (j+k)) i (j+k) n hn) (by rw [Cup.insert, mkHomFromSingle_f])
  rw [← assoc (eqToHom _), comp_f, comp_f, comp_f, w]
  erw [Cup.insert, mkHomFromSingle_f, assoc, assoc, assoc, ← assoc (ιTensorObj ..),
    ι_tensorAll, assoc, assoc, assoc, assoc, ι_tensorAll]
  erw [id_f, id_f, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc,
    comp_id, comp_id, Cup.insert, Cup.insert, mkHomFromSingle_f, mkHomFromSingle_f,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc]
  erw [← whiskerRight_comp_tensorHom_assoc, ← whiskerLeft_comp_tensorHom_assoc,
    ← tensorHom_comp_whiskerRight_assoc, ← tensorHom_comp_whiskerLeft_assoc,
    ← assoc (_ ▷ _) (ιTensorObj ..) _, formula, associator_naturality_assoc,
    unitors_inv_equal, triangle_assoc_comp_right_inv_assoc, unitors_inv_equal]

variable (T : Descent C)
local notation "I" => CochainComplex.Plus.ι C
local notation "B" => CochainComplex.Plus C
local notation "D" => DerivedCategory.Plus C
local notation "E" => cmpL (U := allTensor C) T.total.symm
local notation "J" => cmpR (U := allTensor C) T.total.symm

lemma bounded : ∃ a : left T.bounded ≅ right T.bounded, ∀ x y z : B,
    (E).hom.app (x,y,z) ≫ (I).map (a.hom.app (x,y,z)) =
    (chain C).hom.app ((I).obj x,(I).obj y,(I).obj z) ≫ (J).hom.app (x,y,z) := by
  let A := (CochainComplex.Plus.fullyFaithfulι C).whiskeringRight (B × B × B)
  let t := (E).symm ≪≫ Functor.isoWhiskerLeft (three I) (chain C) ≪≫ J
  refine ⟨A.preimageIso t, fun x y z => ?_⟩
  have h : (I).map ((A.preimageIso (X := left T.bounded) (Y := right T.bounded) t).hom.app (x,y,z)) =
      (E).inv.app (x,y,z) ≫ (chain C).hom.app ((I).obj x,(I).obj y,(I).obj z) ≫ (J).hom.app (x,y,z) :=
    NatTrans.congr_app (A.map_preimage (X := left T.bounded) (Y := right T.bounded) t.hom) (x,y,z)
  rw [h, Iso.hom_inv_id_app_assoc]

omit [∀ M : C, PreservesColimitsOfSize.{0,0} (tensorLeft M)]
  [∀ M : C, PreservesColimitsOfSize.{0,0} (tensorRight M)] in
lemma derived (a : left T.bounded ≅ right T.bounded) :
    ∃ d : left T.derived ≅ right T.derived, ∀ x y z : B,
    (cmpL T.comparison).hom.app (x,y,z) ≫ Q.map (a.hom.app (x,y,z)) =
    d.hom.app (Q.obj x,Q.obj y,Q.obj z) ≫ (cmpR T.comparison).hom.app (x,y,z) := by
  let W := CochainComplex.Plus.quasiIso C
  have : W.ContainsIdentities := by unfold W CochainComplex.Plus.quasiIso; infer_instance
  let A := Localization.fullyFaithfulWhiskeringLeft (three (Q (C := C))) (W.prod (W.prod W)) D
  let t := cmpL T.comparison ≪≫ Functor.isoWhiskerRight a Q ≪≫ (cmpR T.comparison).symm
  refine ⟨A.preimageIso t, fun x y z => ?_⟩
  have h : (A.preimageIso (X := left T.derived) (Y := right T.derived) t).hom.app
      (Q.obj x,Q.obj y,Q.obj z) =
      (cmpL T.comparison).hom.app (x,y,z) ≫ Q.map (a.hom.app (x,y,z)) ≫
        (cmpR T.comparison).inv.app (x,y,z) :=
    NatTrans.congr_app (A.map_preimage (X := left T.derived) (Y := right T.derived) t.hom) (x,y,z)
  rw [h, assoc, assoc, Iso.inv_hom_id_app]
  erw [comp_id]

def ins (i j : ℤ) : singlePlus (𝟙_ C) (i+j) ⟶
    T.bounded.obj (singlePlus (𝟙_ C) i,singlePlus (𝟙_ C) j) :=
  ObjectProperty.homMk (Cup.insert C i j ≫ T.total.inv.app (singlePlus (𝟙_ C) i,singlePlus (𝟙_ C) j))

lemma lawB (a : left T.bounded ≅ right T.bounded)
    (sq : ∀ x y z : B, (E).hom.app (x,y,z) ≫ (I).map (a.hom.app (x,y,z)) =
      (chain C).hom.app ((I).obj x,(I).obj y,(I).obj z) ≫ (J).hom.app (x,y,z)) :
    Law T.bounded (singlePlus (𝟙_ C)) (ins C T) a := by
  have he : push (U := allTensor C) T.total.symm (singlePlus (𝟙_ C)) (ins C T) =
      Cup.insert C := by
    funext i j
    change (Cup.insert C i j ≫ T.total.inv.app (singlePlus (𝟙_ C) i,singlePlus (𝟙_ C) j)) ≫ T.total.hom.app (singlePlus (𝟙_ C) i,singlePlus (𝟙_ C) j) = _
    rw [assoc, Iso.inv_hom_id_app]
    erw [comp_id]
  have t := transport (U := allTensor C) T.total.symm (singlePlus (𝟙_ C)) (ins C T)
    a (chain C) sq
  rw [he] at t
  intro i j k
  exact (I).map_injective (t.mp (chainLaw C) i j k)

variable (d : left T.derived ≅ right T.derived)
omit [∀ M : C, PreservesColimitsOfSize.{0,0} (tensorLeft M)]
  [∀ M : C, PreservesColimitsOfSize.{0,0} (tensorRight M)] in
lemma mul (hd : Law T.derived (gen C) (delta C T) d)
    (i j k : ℤ) (K M N : D) (f : gen C i ⟶ K) (g : gen C j ⟶ M) (h : gen C k ⟶ N) :
    multiply T (multiply T f g) h ≫ d.hom.app (K,M,N) =
      eqToHom (congrArg (gen C) (add_assoc i j k)) ≫ multiply T f (multiply T g h) := by
  have n := d.hom.naturality (X := (gen C i,gen C j,gen C k)) (Y := (K,M,N)) (f,g,h)
  let r := (right T.derived).map (X := (gen C i,gen C j,gen C k)) (Y := (K,M,N)) (f,g,h)
  have t := congrArg (fun z => z ≫ r) (hd i j k)
  dsimp only at t
  rw [assoc, assoc, assoc, assoc] at t
  unfold r at t
  rw [← n] at t
  change _ ≫ _ ≫ m T.derived (m T.derived f g) h ≫ _ = _ ≫ _ ≫ _ ≫ m T.derived f (m T.derived g h) at t
  unfold m at t
  rw [← T.derived.map_comp_assoc, ← T.derived.map_comp] at t
  simp only [prod_comp] at t
  erw [id_comp h, id_comp f] at t
  unfold multiply
  rw [assoc]
  exact t

omit [∀ M : C, PreservesColimitsOfSize.{0,0} (tensorLeft M)]
  [∀ M : C, PreservesColimitsOfSize.{0,0} (tensorRight M)] in
lemma globalLaw (hd : Law T.derived (gen C) (delta C T) d) : Global.{u} C T d := by
  intro R _ S L U b e s _ t ht i j k K M N f g h
  have cast {n m : ℤ} (p : m = n) {Y : DerivedCategory.Plus (ModuleCat.{u} R)}
      (x : generator R n ⟶ Y) :
      recast R p (K := Y) (evalPlus R n x) =
        evalPlus R m (eqToHom (congrArg (generator R) p) ≫ x) := by
    subst n
    simp [recast]
  have tc {n m : ℤ} (p : m = n) {Y : D} (x : generator R n ⟶ U.obj Y) :
      transpose R b s (eqToHom (congrArg (generator R) p) ≫ x) =
      eqToHom (congrArg (gen C) p) ≫ transpose R b s x := by
    subst n
    simp
  have tm {n : ℤ} {Y Z : D} (x : generator R n ⟶ U.obj Y) (y : Y ⟶ Z) :
      transpose R b s (x ≫ U.map y) = transpose R b s x ≫ y := by
    unfold transpose
    rw [b.homEquiv_naturality_right_symm, assoc]
  have ti {n : ℤ} {Y : D} : Function.Injective (transpose R b s (K := Y) (i := n)) :=
    fun _ _ eq => (b.homEquiv _ _).symm.injective ((cancel_epi (s n).hom).mp eq)
  rw [eval_map, cast]
  apply congrArg (evalPlus R (i+j+k))
  apply ti
  rw [tm, tc (add_assoc i j k), ht, ht, ht, ht]
  exact mul C T d hd _ _ _ _ _ _ _ _ _

end Assoc

theorem derivedAssoc : Specs.GeoVolumeTwo.EtaCupAssoc.derivedAssoc.{u} := by
  intro C _ _ _ _ _ _ _ T
  obtain ⟨a,ha⟩ := Assoc.bounded C T
  obtain ⟨d,hd⟩ := Assoc.derived C T a
  have hb := Assoc.lawB C T a ha
  have hl : Law T.derived (gen C) (delta C T) d :=
    (Assoc.transport T.comparison (singlePlus (𝟙_ C)) (Assoc.ins C T) a d hd).mpr
      (fun i j k => congrArg (fun f => Q.map f) (hb i j k))
  exact ⟨a,d,ha,hd,hl,Assoc.mul C T d hl,Assoc.globalLaw C T d hl⟩

/-- Specialization with no preservation hypotheses on sheaf tensor products. -/
theorem sheafAssoc (X : Scheme.{u}) (R : Type u) [Field R] [Finite R]
    [MonoidalPreadditive (ModSheaf X R)] [HasCoproducts.{0} (ModSheaf X R)]
    (T : Descent (ModSheaf X R)) :
    letI : ∀ M : ModSheaf X R, PreservesColimitsOfSize.{0,0} (tensorLeft M) :=
      fun M => (sheafColimits X R M).1
    letI : ∀ M : ModSheaf X R, PreservesColimitsOfSize.{0,0} (tensorRight M) :=
      fun M => (sheafColimits X R M).2
    Triple.Result.{u} (ModSheaf X R) T := by
  exact @derivedAssoc.{u, u+1, u+1} (ModSheaf X R) _ _ _ _ _
    (fun M => (sheafColimits X R M).1) (fun M => (sheafColimits X R M).2) T

end GeoVolumeTwo.EtaCup
