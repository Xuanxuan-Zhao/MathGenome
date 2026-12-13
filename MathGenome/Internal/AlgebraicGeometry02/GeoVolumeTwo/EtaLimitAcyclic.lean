import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Over
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaCech
import Mathlib.CategoryTheory.Limits.ColimitLimit
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Colim
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaLimitAcyclic
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaFiniteSite

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open GeoVolumeTwo.Etale GeoVolumeTwo.Etale.Slice GeoVolumeTwo.FiniteSite
open GeoVolumeTwo.EtaFiniteSite
universe u
noncomputable section
namespace GeoVolumeTwo.EtaLimitAcyclic
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] HasDerivedCategory.standard

section
variable {A : Type (u+1)} [Category.{u} A] {d : continuousChange.{u}}
  {I : Type u} [Category.{u} I] {D : I ⥤ Scheme.{u}} {i j k r : I}

abbrev dir (A : Type (u+1)) [Category.{u} A] (d : continuousChange.{u})
    (D : I ⥤ Scheme.{u}) (a : j ⟶ i) := direct A d (D.map a)

def prodComp {F : Sh (D.obj i) A} {G : Sh (D.obj j) A} {H : Sh (D.obj k) A}
    {a : j ⟶ i} {b : k ⟶ j} (x : F ⟶ (dir A d D a).obj G)
    (y : G ⟶ (dir A d D b).obj H) (c : k ⟶ i) (e : c = b ≫ a) :
    F ⟶ (dir A d D c).obj H :=
  x ≫ push y _ _ (by rw [e,D.map_comp])

lemma prodAssoc {F : Sh (D.obj i) A} {G : Sh (D.obj j) A} {H : Sh (D.obj k) A}
    {K : Sh (D.obj r) A} {a : j ⟶ i} {b : k ⟶ j} {c : r ⟶ k}
    (x : F ⟶ (dir A d D a).obj G) (y : G ⟶ (dir A d D b).obj H)
    (z : H ⟶ (dir A d D c).obj K) :
    prodComp (prodComp x y (b ≫ a) rfl) z (c ≫ b ≫ a) rfl =
    prodComp x (prodComp y z (c ≫ b) rfl) (c ≫ b ≫ a) (Category.assoc ..).symm := by
  unfold prodComp
  rw [Category.assoc, push_comp y z _ (D.map a) (D.map (b ≫ a)) _ (D.map_comp ..) (D.map_comp ..)]

def idLeg {X : Scheme.{u}} (d : continuousChange.{u}) (p : X ⟶ X) (h : p = 𝟙 X)
    (F : Sh X A) : F ⟶ (direct A d p).obj F := by
  subst p
  exact (EtaImages.directId A d X).inv.app F

lemma idLeg_app {X : Scheme.{u}} (p : X ⟶ X) (h : p = 𝟙 X) (F : Sh X A) (U : X.Etale) :
    (idLeg d p h F).hom.app (op U) = F.obj.map (idProjection p h U).op := by
  subst p
  simp only [idLeg, EtaImages.directId, Functor.sheafPushforwardContinuousId',
    Functor.sheafPushforwardContinuousId, Iso.trans_inv, Iso.refl_inv, NatTrans.id_app,
    NatTrans.comp_app]
  erw [Category.id_comp]
  rfl

lemma idLeg_left {X Y : Scheme.{u}} (p : X ⟶ X) (h : p = 𝟙 X)
    {q : Y ⟶ X} {F : Sh X A} {G : Sh Y A} (x : F ⟶ (direct A d q).obj G) :
    idLeg d p h F ≫ push x p q (by rw [h,Category.comp_id]) = x := by
  subst p
  unfold push idLeg
  rw [← Category.assoc, ← NatTrans.naturality]
  have e := NatTrans.congr_app (EtaImages.directUnits A d q).2 G
  simp only [NatTrans.comp_app, Functor.rightUnitor_inv_app, Functor.whiskerLeft_app,
    Category.id_comp] at e
  rw [e.symm, Category.assoc, Iso.inv_hom_id_app]
  exact Category.comp_id x

variable [∀ T : Scheme.{u}, HasProducts.{u} (Sh T A)]
  [∀ {X Y : Scheme.{u}} (f : X ⟶ Y), (direct A d f).IsRightAdjoint]
  (J : ∀ i, Sh (D.obj i) A)

/-- Index by all arrows into the stage so that parallel arrows have separate factors. -/
abbrev factors (d : continuousChange.{u}) (i : I) (t : Σ j, j ⟶ i) :=
  (dir A d D t.2).obj (J t.1)
abbrev big (d : continuousChange.{u}) (i : I) := ∏ᶜ factors J d i
abbrev pr (d : continuousChange.{u}) (a : j ⟶ i) :
    big J d i ⟶ (dir A d D a).obj (J j) := Pi.π (factors J d i) ⟨j,a⟩

/-- Project to the factors indexed by composites with a, then use preservation of products. -/
def trans (d : continuousChange.{u}) [∀ {X Y : Scheme.{u}} (f : X ⟶ Y),
    (direct A d f).IsRightAdjoint] (a : j ⟶ i) :
    big J d i ⟶ (dir A d D a).obj (big J d j) :=
  Pi.lift (fun t : Σ k, k ⟶ j => pr J d (t.2 ≫ a) ≫
    (directComp A d _ _ _ (D.map_comp t.2 a)).inv.app (J t.1)) ≫
    inv (piComparison (dir A d D a) (factors J d j))

lemma trans_pr (a : j ⟶ i) (b : k ⟶ j) (c : k ⟶ i) (e : c = b ≫ a) :
    prodComp (trans J d a) (pr J d b) c e = pr J d c := by
  subst c
  unfold prodComp push trans pr dir
  erw [Category.assoc, inv_piComparison_comp_map_π_assoc, Pi.lift_comp_π_assoc,
    Category.assoc, Iso.inv_hom_id_app, Category.comp_id]

lemma prod_ext (a : j ⟶ i) {F : Sh (D.obj i) A}
    {x y : F ⟶ (dir A d D a).obj (big J d j)}
    (h : ∀ {k : I} (b : k ⟶ j), prodComp x (pr J d b) (b ≫ a) rfl =
      prodComp y (pr J d b) (b ≫ a) rfl) : x = y := by
  apply (cancel_mono (piComparison (dir A d D a) (factors J d j))).mp
  ext ⟨k,b⟩ : 1
  rw [Category.assoc,Category.assoc,piComparison_comp_π]
  have e := h b
  unfold prodComp push at e
  rw [← Category.assoc, ← Category.assoc] at e
  exact (cancel_mono ((directComp A d _ _ _ (D.map_comp b a)).hom.app (J k))).mp e

def enlarged (d : continuousChange.{u}) [∀ {X Y : Scheme.{u}} (f : X ⟶ Y),
    (direct A d f).IsRightAdjoint] : System D A d where
  F := big J d
  tr := trans J d
  unit i U := by
    have e : trans J d (𝟙 i) = idLeg d _ (D.map_id i) (big J d i) := by
      apply prod_ext
      intro k b
      suffices ∀ (c : k ⟶ i) (h : c = b ≫ 𝟙 i),
          prodComp (trans J d (𝟙 i)) (pr J d b) c h =
          prodComp (idLeg d _ (D.map_id i) (big J d i)) (pr J d b) c h from this _ rfl
      intro c h
      have hc : c = b := h.trans (Category.comp_id b)
      subst hc
      rw [trans_pr]
      exact (idLeg_left _ (D.map_id i) (pr J d c)).symm
    rw [e,idLeg_app]
  comp a b := by
    change trans J d (b ≫ a) = prodComp (trans J d a) (trans J d b) (b ≫ a) rfl
    apply prod_ext
    intro r c
    rw [trans_pr, prodAssoc, trans_pr, trans_pr]

variable (S : System D A d) (m : ∀ i, S.F i ⟶ J i)
omit [∀ {X Y : Scheme.{u}} (f : X ⟶ Y), (direct A d f).IsRightAdjoint] in
lemma emb_exists :
    ∃ f : ∀ i, S.F i ⟶ big J d i, ∀ {i j : I} (a : j ⟶ i),
      f i ≫ pr J d a = S.tr a ≫ (dir A d D a).map (m j) := by
  refine ⟨fun i => Pi.lift fun t : Σ j, j ⟶ i =>
    S.tr t.2 ≫ (dir A d D t.2).map (m t.1), ?_⟩
  intros
  rw [pr,Pi.lift_comp_π]

lemma emb_compat (f : ∀ i, S.F i ⟶ big J d i)
    (hf : ∀ {i j : I} (a : j ⟶ i), f i ≫ pr J d a = S.tr a ≫ (dir A d D a).map (m j))
    (a : j ⟶ i) : f i ≫ trans J d a = S.tr a ≫ (dir A d D a).map (f j) := by
  apply prod_ext
  intro k b
  have e := trans_pr J (d := d) a b (b ≫ a) rfl
  unfold prodComp at *
  rw [Category.assoc, e, hf, S.comp]
  unfold push dir
  rw [Category.assoc (S.tr a), Category.assoc, ← NatTrans.naturality,
    Category.assoc (S.tr a), ← Functor.map_comp_assoc, hf]
  simp only [Functor.comp_map, Category.assoc, dir, Functor.map_comp]

lemma emb_mono (hm : ∀ i, Mono (m i)) (f : ∀ i, S.F i ⟶ big J d i)
    (hf : ∀ {i j : I} (a : j ⟶ i), f i ≫ pr J d a = S.tr a ≫ (dir A d D a).map (m j))
    (i : I) : Mono (f i) := by
  have e : S.tr (𝟙 i) = idLeg d _ (D.map_id i) (S.F i) := by
    ext U
    exact (S.unit i U.unop).trans (idLeg_app _ _ _ _).symm
  suffices Mono (f i ≫ pr J d (𝟙 i)) from mono_of_mono (f i) (pr J d (𝟙 i))
  rw [hf]
  rw [e]
  suffices ∀ (p : D.obj i ⟶ D.obj i) (h : p = 𝟙 _),
      Mono (idLeg d p h (S.F i) ≫ (direct A d p).map (m i)) from this _ (D.map_id i)
  intro p h
  subst p
  unfold idLeg
  infer_instance
end

local instance shProducts (A : Type (u+1)) [Category.{u} A] [HasProducts.{u} A]
    (X : Scheme.{u}) : HasProducts.{u} (Sh X A) := by
  intro J
  have : HasLimitsOfShape (Discrete J) A := inferInstance
  exact Sheaf.instHasLimitsOfShape

lemma embeddings (A : Type (u+1)) [Category.{u} A] [HasColimitsOfSize.{u,u} A]
    [∀ T : Scheme.{u}, HasSheafify T.smallEtaleTopology A]
    [∀ T : Scheme.{u}, EnoughInjectives (Sh T A)]
    [∀ T : Scheme.{u}, HasProducts.{u} (Sh T A)]
    (laws : imageLaws A) : Specs.GeoVolumeTwo.EtaLimitAcyclic.embeddings A := by
  intro I _ D d S
  obtain ⟨adj⟩ := laws.1 d
  have right : ∀ {X Y : Scheme.{u}} (f : X ⟶ Y), (direct A d f).IsRightAdjoint :=
    fun f => (adj f).isRightAdjoint
  let J := fun i => Injective.under (S.F i)
  let m := fun i => Injective.ι (S.F i)
  obtain ⟨f,hf⟩ := emb_exists J S m
  refine ⟨enlarged J d, f, ?_, emb_mono J S m (fun i => inferInstance) f hf,
    fun a => emb_compat J S m f hf a⟩
  intro i
  change Injective (∏ᶜ factors J d i)
  have h : ∀ t, Injective (factors J d i t) := by
    intro t
    have := (laws.2.1 (D.map t.2)).1
    exact (adj (D.map t.2)).map_injective _ (inferInstanceAs (Injective (J t.1)))
  infer_instance

theorem embedAb : Specs.GeoVolumeTwo.EtaLimitAcyclic.embedAb.{u} :=
  embeddings.{u} AddCommGrpCat.{u} EtaImages.groups.1

theorem embedMod : Specs.GeoVolumeTwo.EtaLimitAcyclic.embedMod.{u} :=
  fun R _ => embeddings _ (EtaImages.modules R).1

open GeoVolumeTwo.Etale.Cech
section
variable {A : Type (u+1)} [Category.{u} A] [Abelian A] [HasProducts.{u} A]
    {J : Type u} [Category.{u} J] [HasColimitsOfShape J A] [HasExactColimitsOfShape J A]

omit [HasProducts.{u} A] in
lemma exact_pass {K : J ⥤ CochainComplex A ℕ} (c : Cocone K)
    (hc : ∀ n, IsColimit ((HomologicalComplex.eval A (.up ℕ) n).mapCocone c))
    (q : ℕ) (h : ∀ j, (K.obj j).ExactAt q) : c.pt.ExactAt q := by
  let E := HomologicalComplex.eval A (.up ℕ)
  let d (a b : ℕ) : K ⋙ E a ⟶ K ⋙ E b :=
    { app := fun j => (K.obj j).d a b
      naturality := fun _ _ f => (K.map f).comm a b }
  let a := (ComplexShape.up ℕ).prev q
  let b := (ComplexShape.up ℕ).next q
  let S := ShortComplex.mk (d a q) (d q b) (by ext j; exact (K.obj j).d_comp_d ..)
  have hs : S.Exact := by
    rw [ShortComplex.exact_iff_isZero_homology, IsZero.iff_id_eq_zero]
    ext j
    let L := (evaluation J A).obj j
    have hh : (S.map L).Exact := (K.obj j).exactAt_iff q |>.mp (h j)
    have hz := ((S.map L).exact_iff_isZero_homology.mp hh).of_iso (S.mapHomologyIso L).symm
    exact hz.eq_of_src _ _
  rw [HomologicalComplex.exactAt_iff]
  exact colim.exact_mapShortComplex hs (hc a) (hc q) (hc b) (c.pt.d a q) (c.pt.d q b)
    (fun j => (c.ι.app j).comm a q) (fun j => (c.ι.app j).comm q b)

variable {X : Scheme.{u}} {U : X.Etale} {ι : Type u} (V : ι → Over U)
    {F : J ⥤ Sh X A} (c : Cocone F)

def tuples (n : ℕ) : Sh X A ⥤ Discrete (Fin (n+1) → ι) ⥤ A where
  obj M := Discrete.functor fun a => M.obj.obj (op (intersection V n a))
  map f := Discrete.natTrans fun a => f.hom.app (op (intersection V n a.as))
  map_id M := by ext a; rfl
  map_comp f g := by ext a; rfl

/-- Finite products commute with the exact colimit, one product for each cochain degree. -/
lemma exact_rows [Finite ι]
    (hc : ∀ n a, IsColimit ((sheafToPresheaf X.smallEtaleTopology A ⋙
      (evaluation _ A).obj (op (intersection V n a))).mapCocone c))
    (q : ℕ) (h : ∀ j, (cochains V (F.obj j).obj).ExactAt q) :
    (cochains V c.pt.obj).ExactAt q := by
  apply exact_pass ((rows V A).mapCocone c) _ q h
  intro n
  let B := Fin (n+1) → ι
  have hp : PreservesLimitsOfShape (Discrete B) (colim : (J ⥤ A) ⥤ A) := by
    obtain ⟨m,⟨e⟩⟩ := Finite.exists_equiv_fin B
    exact preservesLimitsOfShape_of_equiv (Discrete.equivalence e.symm) _
  have := (preservesColimitsOfShape_lim_iff_preservesLimitsOfShape_colim (Discrete B) J A).mpr hp
  let t := evaluationJointlyReflectsColimits ((tuples V n).mapCocone c) (fun a => hc n a.as)
  exact isColimitOfPreserves lim t
end

section
variable {A : Type (u+1)} [Category.{u} A] [HasColimitsOfSize.{u,u} A] {d : continuousChange.{u}}
  {I : Type u} [Category.{u} I] {D : I ⥤ Scheme.{u}} (S : System D A d)
  (c : Cone D) {G : Sh c.pt A} (l : Legs S c G) {i : I}

/-- Push all later terms down to one fixed stage. Its covers can then be used for every row. -/
def diagram (i : I) : (Over i)ᵒᵖ ⥤ Sh (D.obj i) A where
  obj j := (dir A d D j.unop.hom).obj (S.F j.unop.left)
  map {j k} a := push (S.tr a.unop.left) _ _ (by rw [← D.map_comp, Over.w])
  map_id j := by
    ext U
    cases U
    simp only [push_app]
    exact step_id S _ j.unop
  map_comp {j k r} a b := by
    ext U
    cases U
    simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, push_app]
    exact step_comp S _ a.unop b.unop

def stageCocone (hl : Compatible S c l) (i : I) : Cocone (diagram S i) where
  pt := (direct A d (c.π.app i)).obj G
  ι := {
    app := fun j => push (l j.unop.left) _ _ (c.w j.unop.hom).symm
    naturality := by
      intro j k a
      erw [Functor.const_obj_map,Category.comp_id]
      ext U
      cases U
      simp only [diagram, ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, push_app]
      exact step_leg S _ c l hl a.unop
  }

def stageColimit (h : Formula D c A) (hl : ColimitSheaf S c l)
    (U : (D.obj i).Etale) (hu : qcqs _ U) :
    IsColimit ((sheafToPresheaf (D.obj i).smallEtaleTopology A ⋙
      (evaluation _ A).obj (op U)).mapCocone (stageCocone S c l hl.1 i)) := by
  let E := sheafToPresheaf (D.obj i).smallEtaleTopology A ⋙ (evaluation _ A).obj (op U)
  have ex (s : Cocone (diagram S i ⋙ E)) := (h d S).2 G l hl i U hu |>.2.2.2 s.pt
    (fun j => s.ι.app (op j)) (by
      intro j k a
      have e := s.w a.op
      change ((diagram S i).map a.op).hom.app (op U) ≫ _ = _ at e
      simp only [diagram,push_app] at e
      exact e)
  exact {
    desc := fun s => (ex s).choose
    fac := fun s j => by
      change ((stageCocone S c l hl.1 i).ι.app j).hom.app (op U) ≫ _ = _
      simp only [stageCocone,push_app]
      exact (ex s).choose_spec.1 j.unop
    uniq := fun s m hm => (ex s).choose_spec.2 m (fun j => by
      have e := hm (op j)
      change ((stageCocone S c l hl.1 i).ι.app (op j)).hom.app (op U) ≫ _ = _ at e
      simp only [stageCocone,push_app] at e
      exact e)
  }
end

section
variable {B C : Type (u+1)} [Category.{u} B] [Category.{u} C]
  [HasFiniteProducts B] [HasFiniteProducts C] (H : B ⥤ C) [PreservesFiniteProducts H]
  {ι : Type u} (V : ι → B) (W : ι → C) (e : ∀ i, H.obj (V i) ≅ W i)

def tupleIso {α : Type} [Finite α] (s : α → ι) :
    H.obj (∏ᶜ (V ∘ s)) ≅ ∏ᶜ (W ∘ s) :=
  PreservesProduct.iso H (V ∘ s) ≪≫ Pi.mapIso (fun i => e (s i))

lemma tupleNat {α β : Type} [Finite α] [Finite β] (f : α → β) (s : β → ι) :
    (tupleIso H V W e s).hom ≫ ((FormalCoproduct.mk _ W).mapPower f).φ s =
    H.map (((FormalCoproduct.mk _ V).mapPower f).φ s) ≫
      (tupleIso H V W e (s ∘ f)).hom := by
  apply Pi.hom_ext (f := W ∘ (s ∘ f))
  intro i
  simp only [tupleIso, Iso.trans_hom, PreservesProduct.iso_hom, FormalCoproduct.mapPower_φ,
    Category.assoc, Pi.lift_comp_π, Pi.mapIso_hom_π]
  erw [piComparison_comp_π_assoc, piComparison_comp_π_assoc, ← Functor.map_comp_assoc, Pi.lift_comp_π]
  rfl

variable {A : Type (u+1)} [Category.{u} A] [Abelian A] [HasProducts.{u} A] (P : Cᵒᵖ ⥤ A)
open FormalCoproduct
/-- The product comparisons intertwine every simplicial operator, hence also the alternating differentials. -/
def cosIso :
    (cosimplicialObjectFunctor (FormalCoproduct.mk _ W).cech).obj P ≅
    (cosimplicialObjectFunctor (FormalCoproduct.mk _ V).cech).obj (H.op ⋙ P) :=
  NatIso.ofComponents (fun n => Pi.mapIso (fun s : ToType n → ι =>
    P.mapIso (tupleIso H V W e s).op)) (by
      intro n m f
      apply Pi.hom_ext (f := fun s : ToType m → ι => P.obj (op (H.obj (∏ᶜ (V ∘ s)))))
      intro s
      dsimp [cosimplicialObjectFunctor, evalOp]
      erw [Category.assoc, Category.assoc, Pi.mapIso_hom_π, Pi.lift_comp_π,
        Pi.lift_comp_π_assoc, Pi.mapIso_hom_π_assoc]
      simp only [Functor.mapIso_hom, Iso.op_hom, Category.assoc, ← Functor.map_comp, ← op_comp]
      erw [tupleNat H V W e f.toOrderHom.toFun s]
      rfl)

def rowIso : (cechComplexFunctor W).obj P ≅ (cechComplexFunctor V).obj (H.op ⋙ P) :=
  (AlgebraicTopology.alternatingCofaceMapComplex A).mapIso (cosIso H V W e P)
end

lemma changeLimits {X Y : Scheme.{u}} (p : X ⟶ Y) : PreservesFiniteLimits (change p) := by
  have : PreservesFiniteLimits (change p ⋙ Scheme.Etale.forget X) := by
    change PreservesFiniteLimits (Scheme.Etale.forget Y ⋙ Over.pullback p)
    infer_instance
  exact preservesFiniteLimits_of_reflects_of_preserves _ (Scheme.Etale.forget X)
section
variable {X Y : Scheme.{u}} {U : X.Etale} {Z : Y.Etale} {ι : Type u}
    (V : ι → Over U) (W : ι → Over Z) (p : Y ⟶ X)

def Models : Prop :=
  ∃ e : (change p).obj U ≅ Z, ∀ t, ∃ f : (change p).obj (V t).left ≅ (W t).left,
    f.hom ≫ (W t).hom = (change p).map (V t).hom ≫ e.hom

lemma rows_model (h : Models V W p) {A : Type (u+1)} [Category.{u} A] [Abelian A]
    [HasProducts.{u} A] (d : continuousChange.{u}) (G : Sh Y A) (q : ℕ)
    (ex : (cochains V ((direct A d p).obj G).obj).ExactAt q) :
    (cochains W G.obj).ExactAt q := by
  obtain ⟨e,h⟩ := h
  let H := Over.post (X := U) (change p) ⋙ Over.map e.hom
  have := changeLimits p
  have iso (t : ι) : H.obj (V t) ≅ W t :=
    Over.isoMk (h t).choose (h t).choose_spec
  exact ex.of_iso (rowIso H V W iso ((Over.forget Z).op ⋙ G.obj)).symm

lemma model_cover (h : Models V W p) (hw : Covers W) :
    (⋃ t, Set.range ((change p).map (V t).hom).left) = Set.univ := by
  obtain ⟨e,h⟩ := h
  have hh := (Scheme.ofArrows_mem_smallEtaleTopology_iff _).mp hw
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨t,y,hy⟩ := Set.mem_iUnion.mp (hh.ge (Set.mem_univ (e.hom.left x)))
  obtain ⟨f,hf⟩ := h t
  refine Set.mem_iUnion.mpr ⟨t,f.inv.left y,?_⟩
  let E := ((Scheme.Etale.forget Y) ⋙ Over.forget Y).mapIso e
  have w := congrArg (fun g => (((Scheme.Etale.forget Y) ⋙ Over.forget Y).map g) y)
    (show (W t).hom = f.inv ≫ (change p).map (V t).hom ≫ e.hom by rw [← hf, Iso.inv_hom_id_assoc])
  apply E.hom.homeomorph.injective
  rw [Functor.map_comp,Functor.map_comp,Scheme.Hom.comp_apply,Scheme.Hom.comp_apply] at w
  exact w.symm.trans hy

lemma rebase {T : Scheme.{u}} (g : T ⟶ X) (f : Y ⟶ T) (w : p = f ≫ g)
    (h : Models V W p) :
    Models (fun t => (Over.post (change g)).obj (V t)) W f := by
  obtain ⟨e,h⟩ := h
  let b := MorphismProperty.Over.pullbackComp (P := @AlgebraicGeometry.Etale)
    (Q := ⊤) f g p w
  refine ⟨(b.app U).symm ≪≫ e, fun t => ?_⟩
  obtain ⟨a,ha⟩ := h t
  refine ⟨(b.app (V t).left).symm ≪≫ a, ?_⟩
  simp only [Iso.trans_hom,Iso.symm_hom,Iso.app_inv,Category.assoc,ha]
  rw [← b.inv.naturality_assoc]
  rfl
end

open GeoVolumeTwo.Approximation
section
variable {I : Type u} [Category.{u} I] [IsCofiltered I] (D : I ⥤ Scheme.{u})
    [∀ {i j} (a : i ⟶ j), IsAffineHom (D.map a)]
    [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)]
    (c : Cone D) (hc : IsLimit c)
    {Z : c.pt.Etale} {ι : Type u} [Finite ι] (W : ι → Over Z)
include hc

/-- Descend the star diagram of a finite family before imposing the covering condition. -/
lemma descendFamily (hz : qcqs _ Z) (hw : ∀ t, qcqs _ (W t).left) :
    ∃ (i : I) (U : (D.obj i).Etale) (V : ι → Over U),
      qcqs _ U ∧ (∀ t, qcqs _ (V t).left) ∧ Models V W (c.π.app i) := by
  have := Scheme.compactSpace_of_isLimit D c hc
  obtain ⟨k⟩ := IsCofiltered.nonempty (C := I)
  have := isAffineHom_π_app D c hc k
  have : QuasiSeparatedSpace c.pt := quasiSeparatedSpace_of_quasiSeparated (c.π.app k)
  let B := WidePullbackShape ι
  have : Finite B := inferInstanceAs (Finite (Option ι))
  let F := pathComposition B ⋙ WidePullbackShape.wideCospan Z
    (fun t => (W t).left) (fun t => (W t).hom)
  have hF : ∀ v, Good ((F ⋙ Scheme.Etale.forget _).obj v) := by
    intro v
    apply (good_iff (F.obj v)).mpr
    change Option ι at v
    cases v with
    | none => exact hz
    | some t => exact hw t
  obtain ⟨i,Y,hY,_,⟨e⟩⟩ := diagrams D c hc B (F ⋙ Scheme.Etale.forget _) hF
    PEmpty (fun a => PEmpty.elim a) (fun a => PEmpty.elim a) (fun a => PEmpty.elim a) (fun a => PEmpty.elim a) (fun a => PEmpty.elim a)
  let L (v : B) : (D.obj i).Etale := MorphismProperty.Over.mk ⊤ (Y.obj v).hom (hY v).2
  let a (t : ι) := (Paths.of B).map (WidePullbackShape.Hom.term t)
  let v (t : ι) : L (some t) ⟶ L none :=
    MorphismProperty.Over.homMk (Y.map (a t)).left (Over.w _) trivial
  let E (x : B) : (change (c.π.app i)).obj (L x) ≅ F.obj x :=
    MorphismProperty.Over.isoMk ((Over.forget _).mapIso (e.app x)) (Over.w _)
  refine ⟨i,L none,fun t => Over.mk (v t),(good_iff _).mp (hY none),
    fun t => (good_iff (L (some t))).mp (hY (some t)),E none,fun t => ⟨E (some t),?_⟩⟩
  apply MorphismProperty.Over.Hom.ext
  exact congrArg (fun g => g.left) (e.hom.naturality (a t)).symm

lemma descendCover (hz : qcqs _ Z) (hw : ∀ t, qcqs _ (W t).left) (cov : Covers W) :
    ∃ (i : I) (U : (D.obj i).Etale) (V : ι → Over U),
      qcqs _ U ∧ (∀ t, qcqs _ (V t).left) ∧ Covers V ∧ Models V W (c.π.app i) := by
  obtain ⟨i,U,V,hu,hv,h⟩ := descendFamily D c hc W hz hw
  let F := Scheme.Etale.forget (D.obj i)
  obtain ⟨j,a,ha⟩ := covers D c hc i ι (fun t => F.obj (V t).left) (F.obj U)
    (fun t => (good_iff _).mpr (hv t)) ((good_iff _).mpr hu)
    (fun t => F.map (V t).hom) (model_cover V W _ h cov)
  refine ⟨j,_,_,qcqs_change (D.map a) hu, fun t => qcqs_change (D.map a) (hv t),
    ?_,rebase V W _ (D.map a) _ (c.w a).symm h⟩
  exact (Scheme.ofArrows_mem_smallEtaleTopology_iff _).mpr ha
end

/-- At a stage carrying the cover, each later direct image is injective. Apply the section formula on all intersections and transport row exactness back to the limit. -/
lemma vanishing (A : Type (u+1)) [Category.{u} A] [Abelian A] [HasProducts.{u} A]
    [HasColimitsOfSize.{u,u} A] [AB5.{u} A]
    [∀ T : Scheme.{u}, HasSheafify T.smallEtaleTopology A]
    [∀ T : Scheme.{u}, EnoughInjectives (Sh T A)]
    (laws : imageLaws A)
    (rowsExact : ∀ (X : Scheme.{u}) (M : Sh X A) [Injective M] {U : X.Etale}
      {ι : Type u} (V : ι → Over U), Covers V → ∀ q : ℕ, 0 < q → (cochains V M.obj).ExactAt q)
    (testAll : ∀ (X : Scheme.{u}) (G : Sh X A), criterion G)
    (sections : ∀ {I : Type u} [Category.{u} I] [IsCofiltered I] (D : I ⥤ Scheme.{u})
      [∀ {i j} (a : i ⟶ j), IsAffineHom (D.map a)]
      [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)]
      (c : Cone D), IsLimit c → Formula D c A) :
    Specs.GeoVolumeTwo.EtaLimitAcyclic.vanishing A := by
  intro I _ _ D _ _ _ c hc d T hT G l hl
  have := Scheme.compactSpace_of_isLimit D c hc
  obtain ⟨k⟩ := IsCofiltered.nonempty (C := I)
  have := isAffineHom_π_app D c hc k
  have : QuasiSeparatedSpace c.pt := quasiSeparatedSpace_of_quasiSeparated (c.π.app k)
  apply testAll c.pt G (qcqs c.pt) true (EtaCech.finiteBasis c.pt)
  intro Z hz ι W cov fin hw _ q hq
  have := fin rfl
  obtain ⟨i,U,V,hu,hv,hcov,h⟩ := descendCover D c hc W hz hw cov
  apply rows_model V W _ h d G q
  let s := stageCocone T c l hl.1 i
  apply exact_rows V s (fun n a => stageColimit T c l (sections D c hc) hl _
    (EtaCech.qcProduct hu _ (V ∘ a) (fun t => hv (a t)))) q
  intro j
  have := (laws.2.1 (D.map j.unop.hom)).1
  obtain ⟨adj⟩ := laws.1 d
  have : Injective ((diagram T i).obj j) :=
    (adj (D.map j.unop.hom)).map_injective _ (hT j.unop.left)
  exact rowsExact _ _ V hcov q hq

theorem acyclicAb : Specs.GeoVolumeTwo.EtaLimitAcyclic.acyclicAb.{u} :=
  vanishing AddCommGrpCat.{u} EtaImages.groups.1 EtaCech.rowsAb EtaCech.acyclicAb
    (fun D _ _ _ c hc => (EtaFiniteSite.sections D c hc).1)

theorem acyclicMod : Specs.GeoVolumeTwo.EtaLimitAcyclic.acyclicMod.{u} :=
  fun R _ => vanishing (ModuleCat.{u} R) (EtaImages.modules R).1 (EtaCech.rowsMod R)
    (EtaCech.acyclicMod R) (fun D _ _ _ c hc => (EtaFiniteSite.sections D c hc).2 R)

end GeoVolumeTwo.EtaLimitAcyclic
