import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ETA01
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ETAA08
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaStrict

open CategoryTheory Limits AlgebraicGeometry Opposite
open GeoVolumeTwo.Etale GeoVolumeTwo.Etale.Derived GeoVolumeTwo.Etale.Slice
open GeoVolumeTwo.Continuity GeoVolumeTwo.FiniteSite
universe u
noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] HasDerivedCategory.standard

namespace GeoVolumeTwo.ETA01

theorem detection : Specs.GeoVolumeTwo.ETA01.detection.{u} :=
  ⟨EtaStalk.isoSet, EtaStalk.isoAb, EtaStalk.exactAb⟩

open EtaLimitAcyclic
variable {X S : Scheme.{u}} {d : continuousChange.{u}}

section Constant
variable {J : Type u} [Category.{u} J] (K : J ⥤ AbSheaf X) (c : Cocone K)

abbrev flatMap {F G : AbSheaf X} (d : continuousChange.{u}) (a : F ⟶ G) :
    F ⟶ (direct AddCommGrpCat.{u} d (𝟙 X)).obj G := a ≫ (EtaImages.directId AddCommGrpCat.{u} d X).inv.app G

lemma flat_comp {F G H : AbSheaf X} (a : F ⟶ G)
    (b : G ⟶ (direct AddCommGrpCat.{u} d (𝟙 X)).obj H) :
    flatMap d a ≫ (direct AddCommGrpCat.{u} d (𝟙 X)).map b ≫
      (directComp AddCommGrpCat.{u} d (𝟙 X) (𝟙 X) (𝟙 X) (Category.comp_id _).symm).hom.app H = a ≫ b := by
  rw [flatMap, Category.assoc]
  exact congrArg (a ≫ ·) (idLeg_left (𝟙 X) rfl b)

def flatSystem (d : continuousChange.{u}) :
    FiniteSite.System ((Functor.const Jᵒᵖ).obj X) AddCommGrpCat.{u} d where
  F i := K.obj i.unop
  tr a := flatMap d (K.map a.unop)
  unit i U := by
    change (flatMap d (K.map (𝟙 i.unop))).hom.app (op U) = _
    rw [K.map_id,flatMap, Category.id_comp]
    exact idLeg_app (d := d) (𝟙 X) rfl _ _
  comp a b := by
    change flatMap d (K.map (a.unop ≫ b.unop)) = _
    rw [K.map_comp]
    exact (Category.assoc ..).trans (flat_comp (K.map a.unop) (flatMap d (K.map b.unop))).symm 

abbrev flatLegs (d : continuousChange.{u}) : Legs (flatSystem K d) (constCone Jᵒᵖ X) c.pt :=
  fun i => flatMap d (c.ι.app i.unop)

lemma flat_colimit (d : continuousChange.{u}) (hc : IsColimit c) :
    ColimitSheaf (flatSystem K d) (constCone Jᵒᵖ X) (flatLegs K c d) := by
  constructor
  · intro i j a
    change flatMap d (c.ι.app i.unop) = flatMap d (K.map a.unop) ≫ _ ≫ _
    refine Eq.trans ?_ (flat_comp (K.map a.unop) (flatMap d (c.ι.app j.unop))).symm
    unfold flatMap
    rw [← Category.assoc,c.w]
    rfl
  intro H m hm
  let e := (EtaImages.directId AddCommGrpCat.{u} d X)
  have cond {i j : J} (a : i ⟶ j) : K.map a ≫ m (op j) = m (op i) := by
    have w := hm a.op
    change m (op i) = flatMap d (K.map a) ≫ _ ≫ _ at w
    exact (flat_comp (K.map a) (m (op j))).symm.trans w.symm
  let b : Cocone K := ⟨H,⟨fun i => m (op i) ≫ e.hom.app H, by
    intro i j a
    dsimp
    rw [Category.comp_id, ← Category.assoc,cond]⟩⟩
  have iff (f : c.pt ⟶ H) (i : J) :
      flatLegs K c d (op i) ≫ (direct AddCommGrpCat.{u} d (𝟙 X)).map f = m (op i) ↔
        c.ι.app i ≫ f = b.ι.app i := by
    change (c.ι.app i ≫ e.inv.app _) ≫ _ = _ ↔ _ = m (op i) ≫ e.hom.app _
    rw [Category.assoc, ← e.inv.naturality, ← Category.assoc]
    exact Iso.comp_inv_eq (e.app H)
  exact ⟨hc.desc b, fun i => (iff _ i.unop).mpr (hc.fac b _),
    fun f hf => hc.uniq b f (fun i => (iff f i).mp (hf (op i)))⟩
end Constant

lemma global_filtered (X : Scheme.{u}) [CompactSpace X] [QuasiSeparatedSpace X] (n : ℕ) :
    PreservesFilteredColimitsOfSize.{u,u} (globalClasses X n) := by
  refine ⟨fun J _ _ => ⟨fun {K} => ⟨fun {c} hc => ?_⟩⟩⟩
  let d : continuousChange.{u} := EtaDerived.systems.{u}.1
  obtain ⟨P,hP⟩ := ETAA08.groups d
  let D := (Functor.const Jᵒᵖ).obj X
  have := IsCofiltered.isConnected Jᵒᵖ
  have : ∀ {i j : Jᵒᵖ} (a : i ⟶ j), IsAffineHom (D.map a) :=
    fun _ => inferInstanceAs (IsAffineHom (𝟙 X))
  have : ∀ i, CompactSpace (D.obj i) := fun _ => inferInstanceAs (CompactSpace X)
  have : ∀ i, QuasiSeparatedSpace (D.obj i) := fun _ => inferInstanceAs (QuasiSeparatedSpace X)
  have h := ((hP D (constCone Jᵒᵖ X) (isLimitConstCone _ _) (flatSystem K d)).2
    c.pt (flatLegs K c d) (flat_colimit K c d hc) n).1
  let M := globalClasses X n
  have norm (i : J) : along P (flatMap d (𝟙 (K.obj i))) (identityObject X)
      (overIdentity (𝟙 X)).inv n = 𝟙 _ := by
    have e := h.1 (op i)
    change along P (flatMap d (K.map (𝟙 i))) (identityObject X)
      (overIdentity (𝟙 X)).inv n = 𝟙 _ at e
    rwa [K.map_id] at e
  have act (i : J) {F : AbSheaf X} (f : K.obj i ⟶ F) :
      along P (flatMap d f) (identityObject X) (overIdentity (𝟙 X)).inv n = M.map f := by
    have e := ETAA08.coeff_nat P (𝟙 (K.obj i)) f (identityObject X)
      (overIdentity (𝟙 X)).inv n (flatMap d (𝟙 _)) (flatMap d f) (by
        unfold flatMap
        rw [Category.id_comp,Category.id_comp,← NatTrans.naturality]
        rfl)
    rw [norm,Category.id_comp] at e
    change M.map f = M.map (𝟙 _) ≫ _ at e
    rwa [M.map_id,Category.id_comp,eq_comm] at e
  have desc (s : Cocone (K ⋙ M)) : ∃! f : M.obj c.pt ⟶ s.pt,
      ∀ i, M.map (c.ι.app i) ≫ f = s.ι.app i := by
    obtain ⟨f,hf,hu⟩ := h.2.2.2 s.pt (fun i => s.ι.app i.unop) (by
      intro i j a
      change along P (flatMap d (K.map a.unop)) (identityObject X) (overIdentity (𝟙 X)).inv n ≫ _ = _
      rw [act i.unop]
      exact s.w a.unop)
    refine ⟨f,fun i => ?_,fun g hg => hu g (fun i => ?_)⟩
    · rw [← act]
      exact hf (op i)
    · have hg := hg i.unop
      rw [← act] at hg
      exact hg
  exact ⟨⟨fun s => (desc s).choose,fun s => (desc s).choose_spec.1,
    fun s _ h => (desc s).choose_spec.2 _ h⟩⟩

def globalIso (X : Scheme.{u}) (n : ℕ) : globalClasses X n ≅ H AddCommGrpCat.{u} X n :=
  (EtaSlice.higherPost (inclusion AddCommGrpCat.{u} X) (atObject AddCommGrpCat.{u} (identityObject X)) n).symm

lemma filtered_of_stalks {X S : Scheme.{u}} (M : AbSheaf X ⥤ AbSheaf S)
    (h : ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (s : Point S Ω),
      PreservesFilteredColimitsOfSize.{u,u} (M ⋙ stalkAb s)) :
    PreservesFilteredColimitsOfSize.{u,u} M := by
  refine ⟨fun J _ _ => ⟨fun {K} => ?_⟩⟩
  suffices IsIso (colimit.post K M) from preservesColimit_of_isIso_post M K
  apply (EtaStalk.isoAb S _).mpr
  intro Ω _ _ s
  have := h Ω s
  have : PreservesColimitsOfShape J (M ⋙ stalkAb s) :=
    (h Ω s).preserves_filtered_colimits J
  have eq : (preservesColimitIso (stalkAb s) (K ⋙ M)).inv ≫ (stalkAb s).map (colimit.post K M) =
      (preservesColimitIso (M ⋙ stalkAb s) K).inv := by
    apply colimit.hom_ext
    intro i
    erw [ι_preservesColimitIso_inv_assoc, ← Functor.map_comp, colimit.ι_post]
    exact (ι_preservesColimitIso_inv (M ⋙ stalkAb s) K i).symm
  rw [← isIso_comp_left_iff (preservesColimitIso (stalkAb s) (K ⋙ M)).inv, eq]
  infer_instance

lemma filtered_from_localization (hl : Specs.GeoVolumeTwo.ETA01.localization.{u}) :
    Specs.GeoVolumeTwo.ETA01.filtered.{u} := by
  intro d X S f _ _ n
  apply filtered_of_stalks
  intro Ω _ _ s
  obtain ⟨a,P,h⟩ := hl d
  obtain ⟨_,_,ht⟩ := h f s n
  obtain ⟨R,_,b,_,_,p,⟨hp⟩,w,_⟩ := EtaStrict.strict s
  obtain ⟨_,e,_⟩ := ht R p hp _ w
  let g := Spec.map (CommRingCat.ofHom b) ≫ S.fromSpecStalk (s (IsLocalRing.closedPoint Ω))
  have := QuasiCompact.compactSpace_of_compactSpace (pullback.fst g f)
  have := quasiSeparatedSpace_of_quasiSeparated (pullback.fst g f)
  have := (a (pullback.snd g f)).isLeftAdjoint
  refine ⟨fun J _ _ => ?_⟩
  have := (global_filtered (pullback g f) n).preserves_filtered_colimits J
  have : PreservesColimitsOfShape J (H AddCommGrpCat.{u} (pullback g f) n) :=
    preservesColimitsOfShape_of_natIso (globalIso _ n)
  exact preservesColimitsOfShape_of_natIso e.symm

section Geometry
open EtaStrict
variable {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Point S Ω) (f : X ⟶ S)
  {T : Scheme.{u}} (g : T ⟶ S) (p : (Functor.const (N s)).obj T ⟶ diagram s)
  (w : ∀ i, p.app i ≫ base s i = g)

abbrev sites : N s ⥤ S.Etale := EtaStrict.inclusion s ⋙ Functor.Elements.π (EtaStrict.fiber s)
abbrev family : N s ⥤ Scheme.{u} :=
  sites s ⋙ change f ⋙ Scheme.Etale.forget X ⋙ Over.forget X

def projection : family s f ⟶ diagram s where
  app i := pullback.fst (base s i) f
  naturality i j a := by
    change ((change f).map ((sites s).map a)).left ≫ pullback.fst _ _ = _
    simp [change]

def familyCone : Cone (family s f) where
  pt := pullback g f
  π.app i := pullback.lift (pullback.fst g f ≫ p.app i) (pullback.snd g f)
    (by rw [Category.assoc]; exact (congrArg (pullback.fst g f ≫ ·) (w i)).trans pullback.condition)
  π.naturality i j a := by
    have h : p.app i ≫ (diagram s).map a = p.app j := (Cone.mk _ p).w a
    erw [Functor.const_obj_map, Category.id_comp]
    apply pullback.hom_ext
    · erw [pullback.lift_fst, Category.assoc _ ((family s f).map a), show (family s f).map a ≫ pullback.fst (base s j) f =
        pullback.fst (base s i) f ≫ (diagram s).map a from (projection s f).naturality a,
        pullback.lift_fst_assoc, Category.assoc, h]
    · erw [pullback.lift_snd, Category.assoc _ ((family s f).map a), show (family s f).map a ≫ pullback.snd (base s j) f =
        pullback.snd (base s i) f from ((change f).map ((sites s).map a)).w,
        pullback.lift_snd]

def familyLimit [CategoryTheory.IsConnected (N s)] (hp : IsLimit (Cone.mk _ p)) :
    IsLimit (familyCone s f g p w) := by
  refine isLimitOfIsPullbackOfIsConnected (projection s f) _ _
    (by exact { hom := pullback.fst g f, w := fun i => (pullback.lift_fst ..).symm })
    (fun i => ?_) hp
  change IsPullback _ (pullback.fst g f) (pullback.fst (base s i) f) (p.app i)
  apply IsPullback.of_right _ (pullback.lift_fst ..) (IsPullback.of_hasPullback _ _).flip
  change IsPullback (pullback.lift _ _ _ ≫ pullback.snd (base s i) f) _ _ _
  erw [pullback.lift_snd,w]
  exact (IsPullback.of_hasPullback _ _).flip

lemma affine_step {i j : N s} (a : i ⟶ j) [IsAffineHom ((diagram s).map a)] :
    IsAffineHom ((family s f).map a) := by
  have h : IsPullback ((family s f).map a) (pullback.fst (base s i) f)
      (pullback.fst (base s j) f) ((diagram s).map a) := by
    apply IsPullback.of_right _ ((projection s f).naturality a)
      (IsPullback.of_hasPullback _ _).flip
    erw [show (family s f).map a ≫ pullback.snd (base s j) f =
        pullback.snd (base s i) f from ((change f).map ((sites s).map a)).w,
        show (diagram s).map a ≫ base s j = base s i from ((sites s).map a).w]
    exact (IsPullback.of_hasPullback _ _).flip
  exact MorphismProperty.of_isPullback (P := @IsAffineHom) h.flip inferInstance
end Geometry

section Comparison
open EtaStrict
variable {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Point S Ω) (f : X ⟶ S)
  (a : Adjoints AddCommGrpCat.{u} d) (P : Pull AddCommGrpCat.{u} d)
  {T : Scheme.{u}} (g : T ⟶ S) (p : (Functor.const (N s)).obj T ⟶ diagram s)
  (w : ∀ i, p.app i ≫ base s i = g) (n : ℕ)

abbrev values (F : AbSheaf X) :=
  (relative AddCommGrpCat.{u} f n).obj F

abbrev target := inverseImage AddCommGrpCat.{u} (pullback.snd g f) ⋙
  globalClasses (pullback g f) n

abbrev legAt (F : AbSheaf X) (i : N s) :
    (values f n F).obj (op (stage s i)) ⟶ (target f g n).obj F :=
  along P ((a (pullback.snd g f)).unit.app F) _ (graph s f g p w i) n

lemma graph_natural {i j : N s} (t : i ⟶ j) :
    graph s f g p w i ≫ (change (pullback.snd g f)).map ((change f).map ((sites s).map t)) =
      graph s f g p w j := by
  have h : p.app i ≫ (diagram s).map t = p.app j := (Cone.mk _ p).w t
  apply MorphismProperty.Over.Hom.ext
  change (graph s f g p w i).left ≫
    ((change (pullback.snd g f)).map ((change f).map ((sites s).map t))).left =
    (graph s f g p w j).left
  apply pullback.hom_ext
  · simp [change,graph]
    apply pullback.hom_ext <;> simp
    exact congrArg (pullback.fst g f ≫ ·) h
  · simp [change,graph]

def comparisonCone (F : AbSheaf X) : Cocone ((sites s).op ⋙ values f n F) where
  pt := (target f g n).obj F
  ι.app i := legAt s f a P g p w n F i.unop
  ι.naturality i j t := by
    let r := pullback.snd g f
    let U := (change f).map ((sites s).map t.unop)
    let α := P.map ((a r).unit.app F) n
    erw [Functor.const_obj_map,Category.comp_id]
    change ((classes AddCommGrpCat.{u} X n).obj F).map U.op ≫ α.app _ ≫ _ = α.app _ ≫ _
    erw [← Category.assoc, α.naturality U.op,Category.assoc]
    change _ ≫ ((classes AddCommGrpCat.{u} _ n).obj _).map ((change r).map U).op ≫ _ = _
    erw [← Functor.map_comp, ← op_comp, graph_natural]

abbrev germCone (F : AbSheaf X) : Cocone ((sites s).op ⋙ values f n F) :=
  ((Scheme.pointSmallEtale s).presheafFiberCocone (values f n F)).whisker (EtaStrict.inclusion s).op

def germLimit [(EtaStrict.inclusion s).Initial] (F : AbSheaf X) :
    IsColimit (germCone s f n F) :=
  (Functor.Final.isColimitWhiskerEquiv (EtaStrict.inclusion s).op _).symm
    ((Scheme.pointSmallEtale s).isColimitPresheafFiberCocone _)

def germIso [(EtaStrict.inclusion s).Initial]
    (h : ∀ F, IsColimit (comparisonCone s f a P g p w n F)) :
    relative AddCommGrpCat.{u} f n ⋙ (Scheme.pointSmallEtale s).presheafFiber ≅ target f g n :=
  NatIso.ofComponents (fun F => (germLimit s f n F).coconePointUniqueUpToIso (h F)) (by
    intro F G t
    let e := fun F => (germLimit s f n F).coconePointUniqueUpToIso (h F)
    have fac (F : AbSheaf X) (i : N s) :
        (Scheme.pointSmallEtale s).toPresheafFiber (stage s i) i.val (values f n F) ≫
          (e F).hom = legAt s f a P g p w n F i :=
      (germLimit s f n F).comp_coconePointUniqueUpToIso_hom (h F) (op i)
    apply (germLimit s f n F).hom_ext
    intro i
    change (Scheme.pointSmallEtale s).toPresheafFiber (stage s i.unop) i.unop.val
      (values f n F) ≫ (Scheme.pointSmallEtale s).presheafFiber.map
        ((relative AddCommGrpCat.{u} f n).map t) ≫ (e G).hom =
      (Scheme.pointSmallEtale s).toPresheafFiber (stage s i.unop) i.unop.val
        (values f n F) ≫ (e F).hom ≫ _
    rw [GrothendieckTopology.Point.toPresheafFiber_naturality_assoc, ← Category.assoc
      ((Scheme.pointSmallEtale s).toPresheafFiber ..),fac,fac]
    let r := pullback.snd g f
    exact (ETAA08.coeff_nat P t ((inverseImage AddCommGrpCat.{u} r).map t) _
      (graph s f g p w i.unop) n _ _ ((a r).unit.naturality t)).symm)
end Comparison

section Coefficients
open EtaFiniteSite
variable {Y Z W : Scheme.{u}} (a : Adjoints AddCommGrpCat.{u} d) (F : AbSheaf X)
  {q : Y ⟶ X} {p : Z ⟶ Y} {r : Z ⟶ X} {t : W ⟶ Z} {u' : W ⟶ Y} {v : W ⟶ X}

abbrev transport (h : r = p ≫ q) (G : AbSheaf Z) :
    ((inverseImage AddCommGrpCat.{u} q).obj F ⟶ (direct AddCommGrpCat.{u} d p).obj G) ≃
      (F ⟶ (direct AddCommGrpCat.{u} d r).obj G) :=
  ((a q).homEquiv _ _).trans (Iso.homCongr (Iso.refl _)
    ((directComp AddCommGrpCat.{u} d _ _ _ h).app G))

lemma transport_eq (h : r = p ≫ q) {G : AbSheaf Z}
    (b : (inverseImage AddCommGrpCat.{u} q).obj F ⟶ (direct AddCommGrpCat.{u} d p).obj G) :
    transport (d := d) a F h G b = (a q).unit.app F ≫ EtaFiniteSite.push b q r h := by
  change 𝟙 _ ≫ ((a q).unit.app F ≫ _) ≫ _ = _
  rw [Category.id_comp,Category.assoc]
  rfl

def tr (h : r = p ≫ q) : (inverseImage AddCommGrpCat.{u} q).obj F ⟶ (direct AddCommGrpCat.{u} d p).obj ((inverseImage AddCommGrpCat.{u} r).obj F) := (transport (d := d) a F h _).symm ((a r).unit.app F)

lemma tr_eq (h : r = p ≫ q) :
    (a q).unit.app F ≫ EtaFiniteSite.push (tr (d := d) a F h) q r h = (a r).unit.app F := by
  rw [← transport_eq (d := d) a F]
  exact Equiv.apply_symm_apply .. 

lemma compose_transport (h : r = p ≫ q) (k : v = t ≫ r) (e : u' = t ≫ p)
    {G : AbSheaf W} (b : (inverseImage AddCommGrpCat.{u} r).obj F ⟶
      (direct AddCommGrpCat.{u} d t).obj G) :
    transport (d := d) a F (show v = u' ≫ q by rw [k,h,e,Category.assoc]) G
      (tr (d := d) a F h ≫ EtaFiniteSite.push b _ _ e) = transport (d := d) a F k G b := by
  rw [transport_eq,transport_eq,push_comp _ _ e q r v h k,← Category.assoc,tr_eq (d := d) a F]

lemma tr_comp (h : r = p ≫ q) (k : v = t ≫ r) (e : u' = t ≫ p) :
    tr (d := d) a F (show v = u' ≫ q by rw [k,h,e,Category.assoc]) =
      tr (d := d) a F h ≫ EtaFiniteSite.push (tr (d := d) a F k) _ _ e := by
  apply (transport (d := d) a F (show v = u' ≫ q by rw [k,h,e,Category.assoc]) _).injective
  rw [compose_transport (d := d) a F h k e,transport_eq,transport_eq,tr_eq (d := d) a F,tr_eq (d := d) a F]

lemma tr_id (p : Y ⟶ Y) (hp : p = 𝟙 Y) (q : Y ⟶ X) :
    tr (d := d) a F (show q = p ≫ q by rw [hp,Category.id_comp]) =
      idLeg d p hp ((inverseImage AddCommGrpCat.{u} q).obj F) := by
  subst p
  apply (transport (d := d) a F (Category.id_comp q).symm _).injective
  rw [transport_eq,tr_eq (d := d) a F,transport_eq]
  have e := NatTrans.congr_app (EtaImages.directUnits AddCommGrpCat.{u} d q).1
    ((inverseImage AddCommGrpCat.{u} q).obj F)
  simp only [NatTrans.comp_app, Functor.leftUnitor_inv_app, Functor.whiskerRight_app,
    Category.id_comp] at e
  unfold EtaFiniteSite.push idLeg
  rw [← e,Iso.inv_hom_id_app]
  exact (Category.comp_id _).symm

variable {I : Type u} [Category.{u} I] (D : I ⥤ Scheme.{u})
    (b : D ⟶ (Functor.const I).obj X) (c : Cone D) (g : c.pt ⟶ X)
    (w : ∀ i, g = c.π.app i ≫ b.app i)

lemma base_eq {i j : I} (x : j ⟶ i) : b.app j = D.map x ≫ b.app i :=
  (Category.comp_id _).symm.trans (b.naturality x).symm

def coefficients : FiniteSite.System D AddCommGrpCat.{u} d where
  F i := (inverseImage AddCommGrpCat.{u} (b.app i)).obj F
  tr x := tr (d := d) a F (base_eq D b x)
  unit i U := by rw [tr_id (d := d) a F _ (D.map_id i)]; exact idLeg_app _ _ _ _
  comp x y := tr_comp (d := d) a F (base_eq D b x) (base_eq D b y) (D.map_comp y x)

abbrev coeffLegs : Legs (coefficients (d := d) a F D b) c ((inverseImage AddCommGrpCat.{u} g).obj F) :=
  fun i => tr (d := d) a F (w i)

lemma coeffColimit [CategoryTheory.IsConnected I] :
    ColimitSheaf (coefficients (d := d) a F D b) c (coeffLegs (d := d) a F D b c g w) := by
  refine ⟨fun {i j} x => tr_comp (d := d) a F (base_eq D b x) (w j) (c.w x).symm, ?_⟩
  intro H m hm
  obtain ⟨u,hu⟩ := constant_of_preserves_morphisms'
    (fun i => transport (d := d) a F (w i) H (m i)) (by
      intro j i x
      rw [hm x]
      exact (compose_transport (d := d) a F (base_eq D b x) (w j) (c.w x).symm (m j)).symm)
  have eq (i : I) (z : (inverseImage AddCommGrpCat.{u} g).obj F ⟶ H) :
      coeffLegs (d := d) a F D b c g w i ≫ (direct AddCommGrpCat.{u} d (c.π.app i)).map z = m i ↔
        (a g).homEquiv _ _ z = u := by
    rw [← (transport (d := d) a F (w i) H).injective.eq_iff,hu,transport_eq]
    unfold coeffLegs EtaFiniteSite.push
    rw [Functor.map_comp,Category.assoc,← Functor.comp_map, NatTrans.naturality,
      ← Category.assoc,← Category.assoc]
    rw [Category.assoc ((a (b.app i)).unit.app F)]
    apply iff_of_eq
    apply congrArg (· = u)
    exact congrArg (· ≫ (direct AddCommGrpCat.{u} d g).map z) (tr_eq (d := d) a F (w i))
  refine ⟨((a g).homEquiv _ _).symm u,fun i => (eq i _).mpr (Equiv.apply_symm_apply ..),?_⟩
  exact fun z hz => (Equiv.eq_symm_apply _).mpr ((eq (Classical.arbitrary I) _).mp (hz _))
end Coefficients

section Along
open ETAA08 EtaFiniteSite
variable {Y Z : Scheme.{u}} {q : Y ⟶ X} {p : Z ⟶ Y} {r : Z ⟶ X}
    (P : Pull AddCommGrpCat.{u} d) {U : X.Etale} {V : Y.Etale} {W : Z.Etale}
    (e : V ⟶ (change q).obj U) (j : W ⟶ (change p).obj V)
    (k : W ⟶ (change r).obj U)

abbrev δ {S : ShortComplex (AbSheaf X)} (s : S.ShortExact) (U : X.Etale) (n : ℕ) :=
  (boundary s n).app (op U)
abbrev zeroIso (F : AbSheaf X) (U : X.Etale) := ((P.zero X).app F).app (op U)

lemma along_zero {F : AbSheaf X} {G : AbSheaf Y} (a : F ⟶ (direct AddCommGrpCat.{u} d q).obj G) :
    along P a U e 0 ≫ (zeroIso P G V).hom =
      (zeroIso P F U).hom ≫ a.hom.app (op U) ≫ G.obj.map e.op := by
  have h := NatTrans.congr_app (P.base a) (op U)
  change (P.map a 0).app (op U) ≫ ((P.zero Y).hom.app G).app _ = _ at h
  change (_ ≫ _) ≫ ((P.zero Y).hom.app G).app _ = _
  rw [Category.assoc, ((P.zero Y).hom.app G).naturality,← Category.assoc,h]
  exact Category.assoc .. 

lemma along_delta {S : ShortComplex (AbSheaf X)} {T : ShortComplex (AbSheaf Y)}
    (s : S.ShortExact) (t : T.ShortExact) (a : S ⟶ T.map (direct AddCommGrpCat.{u} d q)) (n : ℕ) :
    δ s U n ≫ along P a.τ₁ U e (n+1) = along P a.τ₃ U e n ≫ δ t V n := by
  have h := NatTrans.congr_app (P.delta s t a n) (op U)
  unfold along δ
  rw [Category.assoc,(boundary t n).naturality,← Category.assoc,← Category.assoc]
  exact congrArg (fun z => z ≫ ((classes AddCommGrpCat.{u} Y (n+1)).obj T.X₁).map e.op) h

lemma along_comp (h : r = p ≫ q)
    (w : k ≫ (cmp h).app U = j ≫ (change p).map e)
    {F : AbSheaf X} {G : AbSheaf Y} {H : AbSheaf Z}
    (a : F ⟶ (direct AddCommGrpCat.{u} d q).obj G)
    (b : G ⟶ (direct AddCommGrpCat.{u} d p).obj H) (n : ℕ) :
    along P (a ≫ EtaFiniteSite.push b q r h) U k n =
      along P a U e n ≫ along P b V j n := by
  induction n generalizing F G H with
  | zero =>
    rw [← cancel_mono (zeroIso P H W).hom,along_zero,Category.assoc,along_zero,
      ← Category.assoc (along P a U e 0),along_zero]
    change _ ≫ (a.hom.app _ ≫ (EtaFiniteSite.push b q r h).hom.app _) ≫ _ = _
    rw [push_app]
    simp only [Category.assoc]
    rw [← Functor.map_comp,← op_comp,w,op_comp,Functor.map_comp,
      ← Category.assoc (G.obj.map e.op), b.hom.naturality]
    simp only [Category.assoc]
    rfl
  | succ n ih =>
    obtain ⟨sys⟩ := (EtaDerived.systems.2.2.2 d).1
    obtain ⟨a',rfl⟩ := liftTransition sys.inj a
    obtain ⟨b',rfl⟩ := liftTransition sys.inj b
    let t : resolution F ⟶ (resolution H).map (direct AddCommGrpCat.{u} d r) :=
      a' ≫ (direct AddCommGrpCat.{u} d q).mapShortComplex.map b' ≫
        (resolution H).mapNatTrans (directComp AddCommGrpCat.{u} d p q r h).hom
    have : Epi (δ (ses F) U n) :=
      conn_epi (Injective.ι F) U n ((atObject AddCommGrpCat.{u} U).map_isZero
        (positive (inclusion AddCommGrpCat.{u} X) (Injective.under F) n))
    rw [← cancel_epi (δ (ses F) U n),← Category.assoc _ (along P a'.τ₁ ..),
      along_delta P e (ses F) (ses G) a',Category.assoc, along_delta P j (ses G) (ses H) b']
    exact (along_delta P k (ses F) (ses H) t n).trans
      ((congrArg (· ≫ δ (ses H) W n) (ih a'.τ₃ b'.τ₃)).trans (Category.assoc ..))
end Along

lemma quotient_iso {C : Type*} [Category* C] [Abelian C] {B D E B' D' E' : C}
    {b : B ⟶ D} {b' : B' ⟶ D'} {z : D ⟶ E} {z' : D' ⟶ E'} [Epi z] [Epi z']
    {w : b ≫ z = 0} {w' : b' ≫ z' = 0}
    (_ex : (ShortComplex.mk b z w).Exact) (ex' : (ShortComplex.mk b' z' w').Exact)
    (i : B ⟶ B') (j : D ⟶ D') (k : E ⟶ E') [IsIso i] [IsIso j]
    (p : b ≫ j = i ≫ b') (q : z ≫ k = j ≫ z') : IsIso k := by
  obtain ⟨l,hl⟩ := ex'.desc' (inv j ≫ z) (by
    change b' ≫ _ = _
    rw [← cancel_epi i,← Category.assoc,← p,Category.assoc,IsIso.hom_inv_id_assoc,w,comp_zero])
  change z' ≫ l = _ at hl
  exact ⟨l,by rw [← cancel_epi z,← Category.assoc,q,Category.assoc,hl,IsIso.hom_inv_id_assoc,
    Category.comp_id],by rw [← cancel_epi z',← Category.assoc,hl,Category.assoc,q,
    IsIso.inv_hom_id_assoc,Category.comp_id]⟩

section Evaluation
open ETAA08
variable (sys : Derived.System AddCommGrpCat.{u} d) (P : Pull AddCommGrpCat.{u} d)
  (U : X.Etale)

abbrev diag (F : AbSheaf X) (n : ℕ) :=
  along P ((sys.adj U.hom).unit.app F) U (EtaSlice.diagObj U) n

lemma diag_iso (F : AbSheaf X) (n : ℕ) : IsIso (diag sys P U F n) := by
  induction n generalizing F with
  | zero =>
    rw [← isIso_comp_right_iff _ (zeroIso P _ (identityObject U.left)).hom]
    unfold diag
    erw [along_zero P (EtaSlice.diagObj U) ((sys.adj U.hom).unit.app F)]
    have := EtaSlice.evalMap_iso AddCommGrpCat.{u} d sys U F
    change IsIso ((zeroIso P F U).hom ≫ EtaSlice.evalMap AddCommGrpCat.{u} d sys U F)
    infer_instance
  | succ n ih =>
    let L := inverseImage AddCommGrpCat.{u} U.hom
    have he : Etale U.hom := U.prop
    have := sys.add U.hom
    have := sys.exactLeft U.hom
    have := (sys.adj U.hom).isLeftAdjoint
    have := ((EtaSlice.groups d sys).1 U.hom).2.2.2
    let s := ses F
    let t := s.map_of_exact L
    let φ : resolution F ⟶ ((resolution F).map L).map (direct AddCommGrpCat.{u} d U.hom) :=
      ⟨(sys.adj U.hom).unit.app _, (sys.adj U.hom).unit.app _, (sys.adj U.hom).unit.app _,
        ((sys.adj U.hom).unit.naturality _).symm, ((sys.adj U.hom).unit.naturality _).symm⟩
    let V := identityObject U.left
    have : Epi (δ s U n) := by
      have := boundary_epi s n (positive (inclusion AddCommGrpCat.{u} X) (Injective.under F) n)
      exact inferInstanceAs (Epi ((atObject AddCommGrpCat.{u} U).map (boundary s n)))
    have : Epi (δ t V n) := by
      have := boundary_epi t n (positive (inclusion AddCommGrpCat.{u} U.left)
        (L.obj (Injective.under F)) n)
      exact inferInstanceAs (Epi ((atObject AddCommGrpCat.{u} V).map (boundary t n)))
    obtain ⟨_,e⟩ := boundary_exact s n
    obtain ⟨_,e'⟩ := boundary_exact t n
    have := ih (resolution F).X₂
    have := ih (resolution F).X₃
    exact quotient_iso (z := δ s U n) (z' := δ t V n) (e.map (atObject AddCommGrpCat.{u} U)) (e'.map (atObject AddCommGrpCat.{u} V))
      (diag sys P U (resolution F).X₂ n) (diag sys P U (resolution F).X₃ n) _
      (coeff_nat P (resolution F).g (L.map (resolution F).g) U (EtaSlice.diagObj U) n _ _
        ((sys.adj U.hom).unit.naturality _)).symm
      (along_delta P (EtaSlice.diagObj U) s t φ n)
end Evaluation

section Bridge
open EtaFiniteSite
variable {Y : Scheme.{u}} (sys : Derived.System AddCommGrpCat.{u} d)
    (P : Pull AddCommGrpCat.{u} d) (F : AbSheaf X) (n : ℕ)

lemma diag_step (U : X.Etale) {p : Y ⟶ U.left} {r : Y ⟶ X} (h : r = p ≫ U.hom)
    (k : identityObject Y ⟶ (change r).obj U) (w : k.left ≫ pullback.fst U.hom r = p) :
    diag sys P U F n ≫ along P (tr (d := d) sys.adj F h) _ (overIdentity p).inv n =
      along P ((sys.adj r).unit.app F) U k n := by
  have hw : k ≫ (cmp h).app U = (overIdentity p).inv ≫ (change p).map (EtaSlice.diagObj U) := by
    apply MorphismProperty.Over.Hom.ext
    change k.left ≫ ((cmp h).app U).left =
      (overIdentity p).inv.left ≫ ((change p).map (EtaSlice.diagObj U)).left
    have e : (overIdentity p).inv.left ≫ pullback.snd (𝟙 U.left) p = 𝟙 Y :=
      (overIdentity p).inv.w
    have e' : k.left ≫ pullback.snd U.hom r = 𝟙 Y := k.w
    have ep : (overIdentity p).inv.left ≫ pullback.fst (𝟙 U.left) p = p := by
      rw [← Category.comp_id (pullback.fst ..),pullback.condition,
        ← Category.assoc,e]
      exact Category.id_comp p
    apply pullback.hom_ext
    · apply pullback.hom_ext <;> simp [EtaFiniteSite.cmp,change,EtaSlice.diagObj,w,ep]
      rw [← Category.assoc,e',Category.id_comp]
    · simp [EtaFiniteSite.cmp,change,EtaSlice.diagObj,e,e']
  exact (along_comp P (EtaSlice.diagObj U) (overIdentity p).inv k h hw
    ((sys.adj U.hom).unit.app F) (tr (d := d) sys.adj F h) n).symm.trans
    (congrArg (fun t => along P t U k n) (tr_eq (d := d) sys.adj F h))

lemma diag_res {U V : X.Etale} (t : V ⟶ U) :
    ((classes AddCommGrpCat.{u} X n).obj F).map t.op ≫ diag sys P V F n =
      diag sys P U F n ≫ along P (tr (d := d) sys.adj F t.w.symm) _
        (overIdentity t.left).inv n := by
  erw [diag_step sys P F n U (p := t.left) t.w.symm (EtaSlice.diagObj V ≫ (change V.hom).map t) (by
    change ((EtaSlice.diagObj V).left ≫ ((change V.hom).map t).left) ≫ pullback.fst U.hom V.hom = t.left
    simp [EtaSlice.diagObj,change])]
  unfold diag along
  rw [← Category.assoc,NatTrans.naturality,Category.assoc,op_comp,Functor.map_comp]
  rfl
end Bridge

lemma transfer_colimit {I : Type u} [Category.{u} I] {C : Type (u+1)} [Category.{u} C]
    [Abelian C] {D : Iᵒᵖ ⥤ C} (c : Cocone D)
    {V : I → C} {f : ∀ {i j : I}, (j ⟶ i) → (V i ⟶ V j)} {l : ∀ i, V i ⟶ c.pt}
    (h : Universal V (@f) l) (e : ∀ i, D.obj (op i) ⟶ V i) [∀ i, IsIso (e i)]
    (step : ∀ {i j : I} (t : j ⟶ i), D.map t.op ≫ e j = e i ≫ f t)
    (leg : ∀ i, e i ≫ l i = c.ι.app (op i)) : Nonempty (IsColimit c) := by
  have desc (s : Cocone D) : ∃! a : c.pt ⟶ s.pt, ∀ i, c.ι.app i ≫ a = s.ι.app i := by
    obtain ⟨a,ha,hu⟩ := h.2.2.2 s.pt (fun i => inv (e i) ≫ s.ι.app (op i)) (by
      intro i j t
      rw [← cancel_epi (e i),← Category.assoc,← step,Category.assoc,
        IsIso.hom_inv_id_assoc,IsIso.hom_inv_id_assoc,s.w])
    refine ⟨a,fun i => ?_,fun b hb => hu b (fun i => ?_)⟩
    · change c.ι.app (op i.unop) ≫ _ = _
      rw [← leg,Category.assoc,ha,IsIso.hom_inv_id_assoc]
    · rw [← cancel_epi (e i),← Category.assoc,leg,hb,IsIso.hom_inv_id_assoc]
  exact ⟨⟨fun s => (desc s).choose, fun s => (desc s).choose_spec.1,
    fun s _ h => (desc s).choose_spec.2 _ h⟩⟩

section Completion
open EtaStrict Functor

def structureMap {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Point S Ω) (f : X ⟶ S) :
    family s f ⟶ (Functor.const _).obj X where
  app i := ((change f).obj (stage s i)).hom
  naturality i j a := by
    erw [Functor.const_obj_map,Category.comp_id]
    exact ((change f).map ((sites s).map a)).w

def Continuous (P : Pull AddCommGrpCat.{u} d) : Prop :=
  ∀ {I : Type u} [Category.{u} I] [IsCofiltered I] (D : I ⥤ Scheme.{u})
    [∀ {i j} (a : i ⟶ j), IsAffineHom (D.map a)]
    [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)]
    (c : Cone D), IsLimit c → ∀ (B : FiniteSite.System D AddCommGrpCat.{u} d)
    (G : AbSheaf c.pt) (l : Legs B c G), ColimitSheaf B c l → ∀ n, global P B c l n

variable (sys : Derived.System AddCommGrpCat.{u} d) (P : Pull AddCommGrpCat.{u} d)
  (hP : Continuous P)
  {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Point S Ω)
  (f : X ⟶ S) [QuasiCompact f] [QuasiSeparated f]
  {T : Scheme.{u}} (g : T ⟶ S) (p : (Functor.const (N s)).obj T ⟶ diagram s)
  (w : ∀ i, p.app i ≫ base s i = g) (n : ℕ)

include hP in
lemma compare (hp : IsLimit (Cone.mk _ p)) (F : AbSheaf X) :
    Nonempty (IsColimit (comparisonCone s f sys.adj P g p w n F)) := by
  have := (EtaStrict.indexing s).2.1
  have := IsCofiltered.isConnected (N s)
  let I := SmallModel.{u} (N s)
  let E := (equivSmallModel.{u} (N s)).symm
  have := IsCofiltered.of_equivalence E.symm
  have := IsCofiltered.isConnected I
  let D := E.functor ⋙ family s f
  let c := (familyCone s f g p w).whisker E.functor
  let b : D ⟶ (Functor.const I).obj X := Functor.whiskerLeft E.functor (structureMap s f)
  let r := pullback.snd g f
  have e (i : I) : r = c.π.app i ≫ b.app i := (pullback.lift_snd ..).symm
  have hc : IsLimit c := (Functor.Initial.isLimitWhiskerEquiv E.functor _).symm
    (familyLimit s f g p w hp)
  have : ∀ {i j : I} (a : i ⟶ j), IsAffineHom (D.map a) :=
    fun a => affine_step s f (E.functor.map a)
  have : ∀ i, CompactSpace (D.obj i) := fun i =>
    QuasiCompact.compactSpace_of_compactSpace (pullback.fst (base s (E.functor.obj i)) f)
  have : ∀ i, QuasiSeparatedSpace (D.obj i) := fun i =>
    quasiSeparatedSpace_of_quasiSeparated (pullback.fst (base s (E.functor.obj i)) f)
  have h := hP D c hc _ _ _ (coeffColimit (d := d) sys.adj F D b c r e) n
  let U := fun i : I => (change f).obj (stage s (E.functor.obj i))
  have (i : I) := diag_iso sys P (U i) F n
  apply Nonempty.map (Functor.Final.isColimitWhiskerEquiv E.functor.op _).toFun
  refine transfer_colimit _ h (fun i => diag sys P (U i) F n) ?_ ?_
  · intro i j t
    exact diag_res sys P F n ((change f).map ((sites s).map (E.functor.map t)))
  · intro i
    exact diag_step sys P F n (U i) (e i) (graph s f g p w (E.functor.obj i))
      (pullback.lift_fst ..)

include hP in
lemma local_formula : formula s f d sys.adj P n := by
  obtain ⟨b⟩ := (EtaStalk.fiberAb.{u,u} S Ω s).1
  let e := EtaSlice.sheafIso AddCommGrpCat.{u} d f n
  refine ⟨e,b,?_⟩
  intro R p hp g w
  let r := pullback.snd g f
  have := (EtaStrict.indexing s).2.2
  let h := fun F => (compare sys P hP s f g p w n hp F).some
  let t := germIso s f sys.adj P g p w n h
  let k := globalIso (pullback g f) n
  refine ⟨k,isoWhiskerRight e.symm (stalkAb s) ≪≫
    isoWhiskerLeft (relative AddCommGrpCat.{u} f n) b ≪≫ t ≪≫
    isoWhiskerLeft (inverseImage AddCommGrpCat.{u} r) k,?_⟩
  intro F i
  have fac : (Scheme.pointSmallEtale s).toPresheafFiber (stage s i) i.val (values f n F) ≫
      t.hom.app F = legAt s f sys.adj P g p w n F i :=
    (germLimit s f n F).comp_coconePointUniqueUpToIso_hom (h F) (op i)
  dsimp only [isoWhiskerRight_hom,isoWhiskerLeft_hom,Iso.trans_hom,NatTrans.comp_app,Functor.whiskerLeft_app,
    Functor.whiskerRight_app,Iso.symm_hom]
  erw [← Category.assoc ((stalkAb s).map _),← Functor.map_comp,Iso.hom_inv_id_app,
    (stalkAb s).map_id,Category.id_comp,Iso.inv_hom_id_app_assoc,← Category.assoc]
  exact congrArg (· ≫ k.hom.app _) fac
end Completion

theorem localization : Specs.GeoVolumeTwo.ETA01.localization.{u} := by
  intro d
  obtain ⟨sys⟩ := (EtaDerived.systems.2.2.2 d).1
  obtain ⟨P,h⟩ := ETAA08.groups d
  have hp : Continuous P := fun D _ _ _ c hc B G l hl n => ((h D c hc B).2 G l hl n).1
  refine ⟨sys.adj,P,?_⟩
  intro X S f _ _ Ω _ _ s n
  exact local_formula sys P hp s f n

theorem filtered : Specs.GeoVolumeTwo.ETA01.filtered.{u} :=
  filtered_from_localization localization
end GeoVolumeTwo.ETA01
