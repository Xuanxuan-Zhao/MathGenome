import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaTorsor
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaLocSys

open AlgebraicGeometry CategoryTheory Limits Opposite GeoVolumeTwo.Etale
universe u
noncomputable section
namespace GeoVolumeTwo.EtaTorsor
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {X B : Scheme.{u}} {M : Type u} [Group M]

omit [Group M] in
lemma label_comp (D : Sheets X M) {U V : X.Etale} (a : V ⟶ U) (m : M) :
    a ≫ D.label U m = D.label V m := by
  unfold Sheets.label
  rw [← Category.assoc, D.t.hom_ext (a ≫ _) (D.t.from V)]

section
variable {Y G : X.Etale} (e : Y ⨯ G ≅ Y ⨯ Y)
  (h : e.hom ≫ prod.fst = prod.fst)
include h

lemma inv_fst : e.inv ≫ prod.fst = prod.fst := by
  rw [← h, e.inv_hom_id_assoc]

def orbit {U : X.Etale} (s : U ⟶ Y) : (U ⟶ G) ≃ (U ⟶ Y) where
  toFun g := prod.lift s g ≫ e.hom ≫ prod.snd
  invFun z := prod.lift s z ≫ e.inv ≫ prod.snd
  left_inv g := by
    have a : prod.lift s (prod.lift s g ≫ e.hom ≫ prod.snd) = prod.lift s g ≫ e.hom := by
      apply prod.hom_ext <;> simp [h]
    dsimp only
    rw [a, Category.assoc, e.hom_inv_id_assoc, prod.lift_snd]
  right_inv z := by
    have a : prod.lift s (prod.lift s z ≫ e.inv ≫ prod.snd) = prod.lift s z ≫ e.inv := by
      apply prod.hom_ext <;> simp [inv_fst e h]
    dsimp only
    rw [a, Category.assoc, e.inv_hom_id_assoc, prod.lift_snd]

lemma orbit_nat {U V : X.Etale} (a : V ⟶ U) (s : U ⟶ Y) (g : U ⟶ G) :
    orbit e h (a ≫ s) (a ≫ g) = a ≫ orbit e h s g := by
  simp [orbit, ← prod.comp_lift, Category.assoc]

omit h [Group M] in
lemma orbit_label (D : Sheets X M) (b : Y ⨯ D.G ≅ Y ⨯ Y)
    (hb : b.hom ≫ prod.fst = prod.fst)
    (r : M → (Y ⟶ Y))
    (hr : ∀ m, prod.lift (𝟙 Y) (D.label Y m) ≫ b.hom ≫ prod.snd = r m)
    {U : X.Etale} (s : U ⟶ Y) (m : M) :
    orbit b hb s (D.label U m) = s ≫ r m := by
  rw [← show orbit b hb (𝟙 Y) (D.label Y m) = r m from hr m,
    ← orbit_nat, Category.comp_id, label_comp]
end

theorem maps : Specs.GeoVolumeTwo.EtaTorsor.maps.{u} := by
  intro X _ M _ _ Y Z r s a
  let R := rep X
  constructor
  · intro h
    refine ⟨R.preimage a, ⟨R.map_preimage _, fun m => R.map_injective ?_⟩,
      fun b hb => R.map_injective (hb.1.trans (R.map_preimage _).symm)⟩
    rw [Functor.map_comp, Functor.map_comp, R.map_preimage]
    exact h m
  · rintro ⟨b, ⟨rfl,h⟩,_⟩ m
    rw [← Functor.map_comp, ← Functor.map_comp,h]

theorem trivial : Specs.GeoVolumeTwo.EtaTorsor.trivial.{u} := by
  intro X _ M _ _ Y r H T t
  obtain ⟨_,_,⟨one,mul⟩,D,e,h,k⟩ := H
  constructor
  · rintro ⟨s⟩
    let a (U : X.Etale) := t.from U ≫ s
    let j : yoneda.obj D.G ≅ yoneda.obj Y :=
      NatIso.ofComponents (fun U => (orbit e h (a U.unop)).toIso) (by
        intro U V f
        ext g
        change orbit e h (a V.unop) (f.unop ≫ g) = f.unop ≫ orbit e h (a U.unop) g
        rw [← orbit_nat, show f.unop ≫ a U.unop = a V.unop by
          unfold a
          rw [← Category.assoc, t.hom_ext (f.unop ≫ _) (t.from V.unop)]])
    let i := yoneda.preimageIso j
    have hi (m : M) : D.i m ≫ i.hom = a D.T ≫ r m := by
      have eq : yoneda.map i.hom = j.hom := yoneda.map_preimage _
      have w := congrArg (fun z : yoneda.obj D.G ⟶ yoneda.obj Y =>
        z.app (op D.T) (D.i m)) eq
      change D.i m ≫ i.hom = orbit e h (a D.T) (D.i m) at w
      rw [w, show D.i m = D.label D.T m by
        unfold Sheets.label
        rw [D.t.hom_ext (D.t.from D.T) (𝟙 _), Category.id_comp]]
      exact orbit_label D e h r k _ _
    refine ⟨D,i,fun m n => ?_⟩
    rw [← Category.assoc,hi,hi,mul,Category.assoc]
  · rintro ⟨D,i,_⟩
    exact ⟨D.t.from T ≫ D.i 1 ≫ i.hom⟩

section
variable [X.smallEtaleTopology.Subcanonical] {Y : X.Etale} {F : SetSheaf X}
  (i : (rep X).obj Y ≅ F) (r : M → (Y ⟶ Y)) (s : M → (F ⟶ F))
  (w : ∀ m, (rep X).map (r m) ≫ i.hom = i.hom ≫ s m)

def sections (U : X.Etale) : (U ⟶ Y) ≃ F.obj.obj (op U) :=
  (((sheafToPresheaf _ _).mapIso i).app (op U)).toEquiv

lemma sections_nat {U V : X.Etale} (a : V ⟶ U) (z : U ⟶ Y) :
    sections i V (a ≫ z) = F.obj.map a.op (sections i U z) :=
  i.hom.hom.naturality_apply a.op z

include w in
omit [Group M] in
lemma sections_act {U : X.Etale} (z : U ⟶ Y) (m : M) :
    sections i U (z ≫ r m) = (s m).hom.app (op U) (sections i U z) :=
  congrArg (fun b : (rep X).obj Y ⟶ F => b.hom.app (op U) z) (w m)

include w in
lemma laws_iff : RightLaws r ↔ RightLaws s := by
  constructor
  · rintro ⟨a,b⟩
    constructor
    · apply (cancel_epi i.hom).mp
      rw [← w,a,(rep X).map_id,Category.id_comp,Category.comp_id]
    · intro m n
      apply (cancel_epi i.hom).mp
      rw [← w,b,Functor.map_comp,Category.assoc,w,← Category.assoc,w,Category.assoc]
  · rintro ⟨a,b⟩
    constructor
    · apply (rep X).map_injective
      apply (cancel_mono i.hom).mp
      rw [w,a,(rep X).map_id,Category.id_comp,Category.comp_id]
    · intro m n
      apply (rep X).map_injective
      apply (cancel_mono i.hom).mp
      rw [w,b,Functor.map_comp,Category.assoc,w,← Category.assoc ((rep X).map (r m)),w,Category.assoc]

include w in
lemma toSheaf (H : SchemeTorsor Y r) : SheafTorsor F s := by
  obtain ⟨_,sur,l,D,e,h,k⟩ := H
  refine ⟨(laws_iff i r s w).mp l,?_,D,
    fun U z => (orbit e h ((sections i U).symm z)).trans (sections i U),?_,?_⟩
  · intro x
    obtain ⟨y,hy⟩ := sur.surj x
    exact ⟨Y,y,hy,⟨sections i Y (𝟙 _)⟩⟩
  · intro U z m
    simp only [Equiv.trans_apply,orbit_label D e h r k, sections_act i r s w,
      Equiv.apply_symm_apply]
  · intro U V a z g
    obtain ⟨b,rfl⟩ := (sections i U).surjective z
    simp only [Equiv.trans_apply, ← sections_nat, Equiv.symm_apply_apply, orbit_nat]

include w in
lemma toScheme (fin : IsFinite Y.hom) (H : SheafTorsor F s) : SchemeTorsor Y r := by
  obtain ⟨l,c,D,e,h,k⟩ := H
  refine ⟨fin,?_,(laws_iff i r s w).mpr l,D,?_⟩
  · constructor
    intro x
    obtain ⟨U,y,hy,⟨z⟩⟩ := c x
    let b := (sections i U).symm z
    exact ⟨b.left y,(congrArg (fun f : U.left ⟶ X => f y) (MorphismProperty.Over.w b)).trans hy⟩
  let E (U : X.Etale) (b : U ⟶ Y) :=
    (e U (sections i U b)).trans (sections i U).symm
  have nat {U V : X.Etale} (a : V ⟶ U) (b : U ⟶ Y) (g : U ⟶ D.G) :
      E V (a ≫ b) (a ≫ g) = a ≫ E U b g := by
    apply (sections i V).injective
    simp only [E,Equiv.trans_apply,sections_nat,Equiv.apply_symm_apply,k]
  let A : Y ⨯ D.G ⟶ Y ⨯ Y := prod.lift prod.fst (E _ prod.fst prod.snd)
  have eval {U : X.Etale} (b : U ⟶ Y) (g : U ⟶ D.G) :
      prod.lift b g ≫ A = prod.lift b (E U b g) := by
    unfold A
    rw [prod.comp_lift, ← nat, prod.lift_fst,prod.lift_snd]
  let L : Y ⨯ Y ⟶ Y ⨯ D.G := prod.lift prod.fst ((E _ prod.fst).symm prod.snd)
  have right : L ≫ A = 𝟙 _ := by
    unfold L
    rw [eval, Equiv.apply_symm_apply, prod.lift_fst_snd]
  have left : A ≫ L = 𝟙 _ := by
    have fst : A ≫ L ≫ prod.fst = prod.fst := by simp [A,L]
    apply prod.hom_ext
    · rw [Category.assoc,fst,Category.id_comp]
    · rw [Category.assoc,Category.id_comp]
      apply (E _ prod.fst).injective
      have t := nat A (prod.fst : Y ⨯ Y ⟶ Y) ((E _ prod.fst).symm prod.snd)
      rw [Equiv.apply_symm_apply,show A ≫ prod.fst = prod.fst from prod.lift_fst ..] at t
      rw [show L ≫ prod.snd = _ from prod.lift_snd .., t]
      exact prod.lift_snd ..
  refine ⟨⟨A,L,left,right⟩,prod.lift_fst ..,fun m => ?_⟩
  change prod.lift _ _ ≫ A ≫ prod.snd = _
  rw [← Category.assoc,eval,prod.lift_snd]
  apply (sections i Y).injective
  simp only [E,Equiv.trans_apply,Equiv.apply_symm_apply,h,
    ← sections_act i r s w,Category.id_comp]
end

lemma locallyConstant [X.smallEtaleTopology.Subcanonical] [Finite M]
    (F : SetSheaf X) (s : M → (F ⟶ F)) (H : SheafTorsor F s)
    (split : ∀ D : Sheets X M, (constantSet X).obj M ≅ (rep X).obj D.G) :
    finiteLocallyConstantSet F := by
  obtain ⟨_,c,D,e,_,k⟩ := H
  intro x
  obtain ⟨U,y,hy,⟨z⟩⟩ := c x
  let j : (Over.forget U).op ⋙ yoneda.obj D.G ≅ (Over.forget U).op ⋙ F.obj :=
    NatIso.ofComponents (fun V => (e V.unop.left (F.obj.map V.unop.hom.op z)).toIso)
      (by
        intro V W f
        ext g
        change e W.unop.left (F.obj.map W.unop.hom.op z) (f.unop.left ≫ g) =
          F.obj.map f.unop.left.op (e V.unop.left (F.obj.map V.unop.hom.op z) g)
        rw [← k, ← ConcreteCategory.comp_apply, ← F.obj.map_comp, ← op_comp, Over.w])
  exact ⟨U,y,hy,M,inferInstance,⟨j.symm ≪≫ Functor.isoWhiskerLeft (Over.forget U).op
    ((sheafToPresheaf _ _).mapIso (split D).symm)⟩⟩

section
variable (f : B ⟶ X)
local instance keep : PreservesFiniteLimits (change f) :=
  inferInstanceAs (PreservesFiniteLimits (MorphismProperty.Over.pullback (@Etale.{u}) ⊤ f))

def Sheets.pull (D : Sheets X M)
    (p : CoverPreserving X.smallEtaleTopology B.smallEtaleTopology (change f)) : Sheets B M where
  T := (change f).obj D.T
  t := IsTerminal.isTerminalObj (change f) _ D.t
  G := (change f).obj D.G
  i m := (change f).map (D.i m)
  cover := by
    have hc := p.cover_preserve ((Scheme.ofArrows_mem_smallEtaleTopology_iff D.i).2 D.cover)
    rw [Sieve.functorPushforward_ofArrows, Scheme.ofArrows_mem_smallEtaleTopology_iff] at hc
    exact hc
  disjoint := by
    intro m n x y eq
    have a (m : M) (x : ((change f).obj D.T).left) :
        pullback.fst D.G.hom f (((change f).map (D.i m)).left x) =
          (D.i m).left (pullback.fst D.T.hom f x) := by
      have w : ((change f).map (D.i m)).left ≫ pullback.fst D.G.hom f =
          pullback.fst D.T.hom f ≫ (D.i m).left := by simp [change]
      exact congrArg (fun b : pullback D.T.hom f ⟶ D.G.left => b x) w
    exact D.disjoint m n _ _ ((a m x).symm.trans
      ((congrArg (pullback.fst D.G.hom f) eq).trans (a n y)))

lemma pullScheme (p : CoverPreserving X.smallEtaleTopology B.smallEtaleTopology (change f))
    (Y : X.Etale) (r : M → (Y ⟶ Y)) (H : SchemeTorsor Y r) :
    SchemeTorsor ((change f).obj Y) (fun m => (change f).map (r m)) := by
  obtain ⟨fin,sur,⟨one,mul⟩,D,e,h,k⟩ := H
  let L := change f
  let C := D.pull f p
  let j := PreservesLimitPair.iso L Y D.G
  let l := PreservesLimitPair.iso L Y Y
  refine ⟨inferInstanceAs (IsFinite (pullback.snd Y.hom f)),
    inferInstanceAs (Surjective (pullback.snd Y.hom f)),⟨?_,?_⟩,
    C,j.symm ≪≫ L.mapIso e ≪≫ l,?_,?_⟩
  · exact (congrArg L.map one).trans (L.map_id _)
  · intro m n
    exact (congrArg L.map (mul m n)).trans (L.map_comp _ _)
  · change (j.inv ≫ L.map e.hom ≫ l.hom) ≫ prod.fst = prod.fst
    simp [l,j,← L.map_comp,h]
  · intro m
    have label : C.label (L.obj Y) m = L.map (D.label Y m) := by
      unfold Sheets.label
      rw [L.map_comp]
      exact congrArg (fun a => a ≫ L.map (D.i m)) (C.t.hom_ext _ (L.map (D.t.from Y)))
    have eq : prod.lift (𝟙 (L.obj Y)) (C.label (L.obj Y) m) ≫ j.inv =
        L.map (prod.lift (𝟙 Y) (D.label Y m)) := by
      apply (cancel_mono j.hom).mp
      rw [label]
      change (prod.lift (𝟙 (L.obj Y)) (L.map (D.label Y m)) ≫ j.inv) ≫ j.hom = _
      rw [Category.assoc,j.inv_hom_id,Category.comp_id]
      apply prod.hom_ext <;> simp [j,← L.map_comp]
    change prod.lift (𝟙 (L.obj Y)) (C.label (L.obj Y) m) ≫
      (j.inv ≫ L.map e.hom ≫ l.hom) ≫ prod.snd = L.map (r m)
    rw [Category.assoc, ← Category.assoc, eq]
    rw [Category.assoc,show l.hom ≫ prod.snd = L.map prod.snd by simp [l],
      ← L.map_comp, ← L.map_comp,k]
end

lemma classifyWith (cl : Specs.GeoVolumeTwo.EtaLocSys.classification.{u})
    (sp : ∀ (X : Scheme.{u}) [X.smallEtaleTopology.Subcanonical]
      (M : Type u) (D : Sheets X M), (constantSet X).obj M ≅ (rep X).obj D.G) :
    Specs.GeoVolumeTwo.EtaTorsor.classification.{u} := by
  intro X _ M _ _ F s
  constructor
  · intro H
    obtain ⟨V,⟨i⟩⟩ := (cl X F).mp (locallyConstant F s H (sp X M))
    let Y := V.obj
    let j : (rep X).obj Y ≅ F := i
    let r (m : M) := (rep X).preimage (j.hom ≫ s m ≫ j.inv)
    have w (m : M) : (rep X).map (r m) ≫ j.hom = j.hom ≫ s m := by
      unfold r
      rw [Functor.map_preimage, Category.assoc, Category.assoc, j.inv_hom_id,
        Category.comp_id]
    exact ⟨Y,r,toScheme j r s w V.property H,j,w⟩
  · rintro ⟨Y,r,H,i,w⟩
    exact toSheaf i r s w H

lemma changeWith (pb : Specs.GeoVolumeTwo.EtaLocSys.pullbacks.{u})
    (pc : ∀ {B X : Scheme.{u}} (f : B ⟶ X),
      CoverPreserving X.smallEtaleTopology B.smallEtaleTopology (change f)) :
    Specs.GeoVolumeTwo.EtaTorsor.baseChange.{u} := by
  intro B X _ _ f M _ _ Y r H
  refine ⟨pullScheme f (pc f) Y r H,?_⟩
  rintro F s ⟨i,w⟩
  obtain ⟨j⟩ := (pb f).2
  let L := inverseImage (Type u) f
  refine ⟨j.symm.app Y ≪≫ L.mapIso i,fun m => ?_⟩
  have a : (rep B).map ((change f).map (r m)) ≫ j.inv.app Y =
      j.inv.app Y ≫ L.map ((rep X).map (r m)) := j.inv.naturality _
  change (rep B).map ((change f).map (r m)) ≫ j.inv.app Y ≫ L.map i.hom =
    (j.inv.app Y ≫ L.map i.hom) ≫ L.map (s m)
  rw [← Category.assoc,a,Category.assoc,Category.assoc,← L.map_comp,w,L.map_comp]

/-- Under any equivariant representation, a global section of the sheaf
is equivalent to a labelled trivialization of the cover. -/
lemma trivialOfRepresentation [X.smallEtaleTopology.Subcanonical] [Finite M]
    {F : SetSheaf X} {s : M → (F ⟶ F)} {Y : X.Etale} {r : M → (Y ⟶ Y)}
    (H : SchemeTorsor Y r) (h : Represents F s Y r) (T : X.Etale) (t : IsTerminal T) :
    Nonempty (F.obj.obj (op T)) ↔ ∃ (D : Sheets X M) (i : D.G ≅ Y),
      ∀ m n, D.i m ≫ i.hom ≫ r n = D.i (m * n) ≫ i.hom := by
  obtain ⟨i,_⟩ := h
  exact (sections i T).nonempty_congr.symm.trans (trivial X M Y r H T t)

theorem classification : Specs.GeoVolumeTwo.EtaTorsor.classification.{u} :=
  classifyWith EtaLocSys.classification fun _ _ _ D =>
    EtaLocSys.splitConstant D.t D.i D.cover D.disjoint

theorem baseChange : Specs.GeoVolumeTwo.EtaTorsor.baseChange.{u} :=
  changeWith EtaLocSys.pullbacks EtaImages.pushCover

end GeoVolumeTwo.EtaTorsor
