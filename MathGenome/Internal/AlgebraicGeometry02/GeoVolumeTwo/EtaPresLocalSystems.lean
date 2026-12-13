import Mathlib.CategoryTheory.Sites.Adjunction
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaPresLocalSystems
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaImages
import Mathlib.Algebra.Category.ModuleCat.Biproducts

open AlgebraicGeometry CategoryTheory Limits Opposite GeoVolumeTwo.Etale
universe u
noncomputable section
namespace GeoVolumeTwo.EtaPresLocalSystems
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {X : Scheme.{u}} {R : Type u} [CommRing R]

theorem of_iso : Specs.GeoVolumeTwo.EtaPresLocalSystems.isoType.{u} := by
  intro X R _ F G e h x
  obtain ⟨U,y,hy,A,hA,⟨i⟩⟩ := h x
  exact ⟨U,y,hy,A,hA,⟨Functor.isoWhiskerLeft (Over.forget U).op ((sheafToPresheaf _ _).mapIso e.symm) ≪≫ i⟩⟩

abbrev res (R : Type u) [CommRing R] (U : X.Etale) :=
  restrict (ModuleCat.{u} R) GeoVolumeTwo.EtaImages.continuity.2 U.hom

lemma resLeft (U : X.Etale) : (res R U).IsLeftAdjoint := by
  exact ((GeoVolumeTwo.EtaImages.adjoints (ModuleCat.{u} R) GeoVolumeTwo.EtaImages.continuity.1 U.hom).ofNatIsoLeft
    (GeoVolumeTwo.EtaImages.sliceIso _ GeoVolumeTwo.EtaImages.continuity.2 U.hom)).isLeftAdjoint

def forgetToSlice (U : X.Etale) : U.left.Etale ⥤ Over U where
  obj V := Over.mk (MorphismProperty.Over.homMk (B := U) (A := (post U.hom).obj V) V.hom rfl)
  map f := Over.homMk ((post U.hom).map f) (by
    apply (Scheme.Etale.forget X ⋙ Over.forget X).map_injective
    exact MorphismProperty.Over.w f)

def sliceToSite (U : X.Etale) : Over U ⥤ U.left.Etale where
  obj V := MorphismProperty.Over.mk ⊤ V.hom.left (by infer_instance)
  map {V W} f := MorphismProperty.Over.homMk f.left.left (by
    exact congrArg (fun k : V.left ⟶ U => k.left) (Over.w f))


abbrev sl (U : X.Etale) (F : ModSheaf X R) := (Over.forget U).op ⋙ F.obj

/-- Transport a slice trivialization to the étale site of the neighbourhood, where restriction is a left adjoint. -/
def forward {U : X.Etale} {F G : ModSheaf X R} (e : sl U F ≅ sl U G) :
    (res R U).obj F ≅ (res R U).obj G :=
  (fullyFaithfulSheafToPresheaf _ _).preimageIso
    (Functor.isoWhiskerLeft (forgetToSlice U).op e)

def backIso (U : X.Etale) :
    sliceToSite U ⋙ post U.hom ≅ Over.forget U :=
  NatIso.ofComponents (fun V => MorphismProperty.Over.isoMk (Iso.refl _) (by
    simp only [Iso.refl_hom, Category.id_comp]
    exact (MorphismProperty.Over.w V.hom).symm)) (by
      intro V W f
      apply (Scheme.Etale.forget X ⋙ Over.forget X).map_injective
      change f.left.left ≫ 𝟙 _ = 𝟙 _ ≫ f.left.left
      simp)

def backward {U : X.Etale} {F G : ModSheaf X R}
    (e : (res R U).obj F ≅ (res R U).obj G) : sl U F ≅ sl U G :=
  Functor.isoWhiskerRight (NatIso.op (backIso U)) F.obj ≪≫
  Functor.isoWhiskerLeft (sliceToSite U).op ((sheafToPresheaf _ _).mapIso e) ≪≫
  Functor.isoWhiskerRight (NatIso.op (backIso U)).symm G.obj

def refineIso {U V : X.Etale} (p : V ⟶ U) {F G : ModSheaf X R}
    (e : sl U F ≅ sl U G) : sl V F ≅ sl V G :=
  Functor.isoWhiskerLeft (Over.map p).op e

lemma common {U V : X.Etale} {x : X} {y : U.left} {z : V.left}
    (hy : U.hom y = x) (hz : V.hom z = x) :
    ∃ (W : X.Etale) (w : W.left), W.hom w = x ∧ Nonempty (W ⟶ U) ∧ Nonempty (W ⟶ V) := by
  obtain ⟨w, hw, _⟩ := Scheme.Pullback.exists_preimage_pullback
    (f := U.hom) (g := V.hom) y z (hy.trans hz.symm)
  let W : X.Etale := MorphismProperty.Over.mk ⊤ (pullback.fst U.hom V.hom ≫ U.hom) (by infer_instance)
  exact ⟨W,w, (congrArg U.hom.base hw).trans hy,
    ⟨MorphismProperty.Over.homMk (pullback.fst _ _) rfl⟩,
    ⟨MorphismProperty.Over.homMk (pullback.snd _ _) pullback.condition.symm⟩⟩


def unitObj (X : Scheme.{u}) : X.Etale :=
  MorphismProperty.Over.mk ⊤ (𝟙 X) (by infer_instance)

def term (X : Scheme.{u}) : IsTerminal (unitObj X) :=
  IsTerminal.ofUniqueHom (fun V => MorphismProperty.Over.homMk V.hom (Category.comp_id _))
    (fun V f => by
      apply (Scheme.Etale.forget X ⋙ Over.forget X).map_injective
      exact (Category.comp_id f.left).symm.trans (MorphismProperty.Over.w f))

instance constLeft : (constantMod X R).IsLeftAdjoint :=
  (constantSheafAdj _ _ (term X)).isLeftAdjoint

lemma joint {ι : Type} [Finite ι] (P : ι → X.Etale → Prop)
    (mono : ∀ i {U V : X.Etale}, (V ⟶ U) → P i U → P i V)
    (x : X) (h : ∀ i, ∃ (U : X.Etale) (y : U.left), U.hom y = x ∧ P i U) :
    ∃ (U : X.Etale) (y : U.left), U.hom y = x ∧ ∀ i, P i U := by
  classical
  let := Fintype.ofFinite ι
  suffices ∀ s : Finset ι, ∃ (U : X.Etale) (y : U.left), U.hom y = x ∧ ∀ i ∈ s, P i U by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨unitObj X, x, rfl, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨U,y,hy,hu⟩ := h i
    obtain ⟨V,z,hz,hv⟩ := ih
    obtain ⟨W,w,hw,⟨p⟩,⟨q⟩⟩ := common hy hz
    refine ⟨W,w,hw,fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact mono _ p hu
    · exact mono _ q (hv j hj)

theorem of_coproduct : Specs.GeoVolumeTwo.EtaPresLocalSystems.coproductType.{u} := by
  intro X _ R _ _ n F c hc h x
  let P (i : Fin n) (U : X.Etale) := ∃ A : ModuleCat.{u} R, Finite A ∧
    Nonempty (sl U (F i) ≅ sl U ((constantMod X R).obj A))
  obtain ⟨U,y,hy,hU⟩ := joint P (by
    rintro i V W p ⟨A,hA,⟨e⟩⟩
    exact ⟨A,hA,⟨refineIso p e⟩⟩) x (fun i => h i x)
  unfold P at hU
  choose A hA e using hU
  have := resLeft (R := R) U
  have : (constantMod X R ⋙ res R U).IsLeftAdjoint := Functor.isLeftAdjoint_comp _ _
  have : Finite (⨁ A : ModuleCat.{u} R) :=
    Finite.of_injective _ (ModuleCat.biproductIsoPi A).toLinearEquiv.injective
  refine ⟨U,y,hy,⨁ A,inferInstance,⟨backward ?_⟩⟩
  exact IsColimit.coconePointsIsoOfNatIso (isColimitOfPreserves (res R U) hc)
    (isColimitOfPreserves (constantMod X R ⋙ res R U) (biproduct.isColimit A))
    (Discrete.natIso fun i => forward (e i.as).some)



abbrev inc (X : Scheme.{u}) (A : ModuleCat.{u} R) :=
  toSheafify X.smallEtaleTopology ((Functor.const X.Etaleᵒᵖ).obj A)

lemma hit {U : X.Etale} (S : Sieve U) (h : S ∈ X.smallEtaleTopology U) (y : U.left) :
    ∃ (V : X.Etale) (p : V ⟶ U) (z : V.left), p.left z = y ∧ S p := by
  obtain ⟨ι,V,g,rfl⟩ := S.exists_eq_ofArrows
  rw [Scheme.ofArrows_mem_smallEtaleTopology_iff] at h
  obtain ⟨i,z,hz⟩ := Set.mem_iUnion.mp (h.symm ▸ Set.mem_univ y :
      y ∈ ⋃ i, Set.range (g i).left)
  exact ⟨_,g i,z,hz,Sieve.ofArrows_mk _ _ i⟩

lemma inc_inj (A : ModuleCat.{u} R) (U : X.Etale) (y : U.left) :
    Function.Injective ((inc X A).app (op U)) := by
  intro a b h
  obtain ⟨V,p,z,hz,hp⟩ := hit _ (Presheaf.equalizerSieve_mem X.smallEtaleTopology
    (inc X A) (X := op U) a b h) y
  exact hp


lemma finiteHit {ι : Type u} [Finite ι] {U : X.Etale} (y : U.left)
    (S : ι → Sieve U) (h : ∀ i, S i ∈ X.smallEtaleTopology U) :
    ∃ (V : X.Etale) (p : V ⟶ U) (z : V.left), p.left z = y ∧ ∀ i, S i p := by
  classical
  let := Fintype.ofFinite ι
  have aux : ∀ s : Finset ι, ∃ T ∈ X.smallEtaleTopology U, ∀ i ∈ s, T ≤ S i := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨⊤, X.smallEtaleTopology.top_mem _, by simp⟩
    | @insert i s _ ih =>
      obtain ⟨T,hT,hTs⟩ := ih
      refine ⟨_,X.smallEtaleTopology.intersection_covering hT (h i),fun j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact inf_le_right
      · exact inf_le_left.trans (hTs j hj)
  obtain ⟨T,hT,hs⟩ := aux Finset.univ
  obtain ⟨V,p,z,hz,hp⟩ := hit _ hT y
  exact ⟨V,p,z,hz, fun i => hs i (Finset.mem_univ _) _ hp⟩

abbrev con (X : Scheme.{u}) (A : ModuleCat.{u} R) := (constantMod X R).obj A

lemma const_ext {U : X.Etale} {A : ModuleCat.{u} R} {G : ModSheaf X R}
    (a b : sl U (con X A) ⟶ sl U G)
    (h : ∀ (V : Over U) (x : A), a.app (op V) ((inc X A).app (op V.left) x) =
      b.app (op V) ((inc X A).app (op V.left) x)) : a = b := by
  apply NatTrans.ext
  funext T
  obtain ⟨V⟩ := T
  ext s
  have hs := Presheaf.imageSieve_mem X.smallEtaleTopology (inc X A) (U := op V.left) s
  apply G.property.isSeparated _ _ hs
  intro W p hp
  obtain ⟨x,hx⟩ := hp
  let q : Over.mk (p ≫ V.hom) ⟶ V := Over.homMk p
  exact (a.naturality_apply q.op s).symm.trans
    ((congrArg (fun t => a.app (op (Over.mk (p ≫ V.hom))) t) hx.symm).trans
      ((h _ x).trans ((congrArg (fun t => b.app (op (Over.mk (p ≫ V.hom))) t) hx).trans
        (b.naturality_apply q.op s))))

abbrev smap (U : X.Etale) {F G : ModSheaf X R} (f : F ⟶ G) : sl U F ⟶ sl U G :=
  Functor.whiskerLeft (Over.forget U).op f.hom

lemma inc_res {U V : X.Etale} (p : V ⟶ U) (A : ModuleCat.{u} R) (a : A) :
    (con X A).obj.map p.op ((inc X A).app (op U) a) = (inc X A).app (op V) a :=
  ((inc X A).naturality_apply p.op a).symm

lemma inc_map {A B : ModuleCat.{u} R} (g : A ⟶ B) (V : X.Etale) (a : A) :
    ((constantMod X R).map g).hom.app (op V) ((inc X A).app (op V) a) =
    (inc X B).app (op V) (g a) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app
    (toSheafify_naturality X.smallEtaleTopology ((Functor.const X.Etaleᵒᵖ).map g)).symm (op V)) a


lemma val_res {U : X.Etale} {A B : ModuleCat.{u} R}
    (f : sl U (con X A) ⟶ sl U (con X B)) {W V : Over U} (p : W ⟶ V) (a : A) :
    (con X B).obj.map p.left.op (f.app (op V) ((inc X A).app (op V.left) a)) =
      f.app (op W) ((inc X A).app (op W.left) a) :=
  (f.naturality_apply p.op ((inc X A).app (op V.left) a)).symm.trans
    (congrArg (fun t => f.app (op W) t) (inc_res p.left A a))

/-- Lift the images of all elements on one refinement. Injectivity of constant sections on a nonempty object forces the lifts to be linear. -/
lemma local_map {U : X.Etale} (y : U.left) {A B : ModuleCat.{u} R} [Finite A]
    (f : sl U (con X A) ⟶ sl U (con X B)) :
    ∃ (V : X.Etale) (p : V ⟶ U) (z : V.left), p.left z = y ∧
      ∃ g : A ⟶ B, Functor.whiskerLeft (Over.map p).op f =
        smap V ((constantMod X R).map g) := by
  let T := Over.mk (𝟙 U)
  let s := (inc X A).app (op U) ≫ f.app (op T)
  obtain ⟨V,p,z,hz,hp⟩ := finiteHit y
    (fun a : A => Presheaf.imageSieve (inc X B) (U := U) (s a))
    (fun a => Presheaf.imageSieve_mem _ _ _)
  let t := s ≫ (con X B).obj.map p.op
  have hl : ∀ a : A, ∃ b : B, (inc X B).app (op V) b = t a := hp
  choose l h using hl
  have inj := inc_inj B V z
  let g : A ⟶ B := ModuleCat.ofHom {
    toFun := l
    map_add' := fun a b => inj (by rw [map_add, h, h, h, map_add])
    map_smul' := fun r a => inj (by simp only [RingHom.id_apply, map_smul, h]) }
  refine ⟨V,p,z,hz,g,const_ext _ _ ?_⟩
  intro W a
  let d : Over.mk p ⟶ T := Over.homMk p (Category.comp_id _)
  let q : (Over.map p).obj W ⟶ Over.mk p := Over.homMk W.hom rfl
  have he : f.app (op (Over.mk p)) ((inc X A).app (op V) a) = (inc X B).app (op V) (g a) :=
    (val_res f d a).symm.trans (h a).symm
  exact (val_res f q a).symm.trans ((congrArg (fun b => (con X B).obj.map W.hom.op b) he).trans
    ((inc_res W.hom B (g a)).trans (inc_map g W.left a).symm))


lemma local_square {U : X.Etale} (y : U.left) {A B : ModuleCat.{u} R} [Finite A]
    {F G : ModSheaf X R} (f : F ⟶ G) (i : sl U F ≅ sl U (con X A))
    (j : sl U G ≅ sl U (con X B)) :
    ∃ (V : X.Etale) (p : V ⟶ U) (z : V.left), p.left z = y ∧
      ∃ g : A ⟶ B, (res R V).map f ≫ (forward (refineIso p j)).hom =
        (forward (refineIso p i)).hom ≫ (res R V).map ((constantMod X R).map g) := by
  obtain ⟨V,p,z,hz,g,hg⟩ := local_map y (i.inv ≫ smap U f ≫ j.hom)
  refine ⟨V,p,z,hz,g,?_⟩
  have h : smap V f ≫ (refineIso p j).hom =
      (refineIso p i).hom ≫ smap V ((constantMod X R).map g) := by
    rw [← hg]
    change _ = (refineIso p i).hom ≫ (refineIso p i).inv ≫ smap V f ≫ (refineIso p j).hom
    rw [Iso.hom_inv_id_assoc]
  apply Sheaf.hom_ext
  exact congrArg (Functor.whiskerLeft (forgetToSlice V).op) h

theorem of_cokernel : Specs.GeoVolumeTwo.EtaPresLocalSystems.cokernelType.{u} := by
  intro X _ R _ _ F G f c hc hF hG x
  obtain ⟨U,y,hy,A,hA,⟨i⟩⟩ := hF x
  obtain ⟨V,z,hz,B,hB,⟨j⟩⟩ := hG x
  obtain ⟨W,w,hw,⟨p⟩,⟨q⟩⟩ := common hy hz
  obtain ⟨T,r,t,ht,g,hg⟩ := local_square w f (refineIso p i) (refineIso q j)
  have htx : T.hom t = x := by
    exact (congrArg (fun k : T.left ⟶ X => k t) (MorphismProperty.Over.w r).symm).trans
      ((congrArg W.hom.base ht).trans hw)
  have := resLeft (R := R) T
  have : (constantMod X R ⋙ res R T).IsLeftAdjoint := Functor.isLeftAdjoint_comp _ _
  have : Finite (cokernel g : ModuleCat.{u} R) := Finite.of_surjective _ ((ModuleCat.epi_iff_surjective (cokernel.π g)).mp inferInstance)
  refine ⟨T,t,htx,cokernel g,inferInstance,⟨backward ?_⟩⟩
  refine IsColimit.coconePointsIsoOfNatIso (isColimitOfPreserves (res R T) hc)
    (isColimitOfPreserves (constantMod X R ⋙ res R T) (cokernelIsCokernel g))
    (parallelPairIsoMk (forward (refineIso r (refineIso p i)))
      (forward (refineIso r (refineIso q j))) hg ?_)
  change (res R T).map (0 : F ⟶ G) ≫ _ =
    _ ≫ (constantMod X R ⋙ res R T).map (0 : A ⟶ B)
  simp


variable {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    {Y Z : Scheme.{u}}

lemma section_open (f : Y ⟶ X) [Etale f] (s : X ⟶ Y) (h : s ≫ f = 𝟙 X) :
    IsOpenImmersion s := by
  have : Mono s := mono_of_mono_fac h
  have : Etale (s ≫ f) := h.symm ▸ inferInstanceAs (Etale (𝟙 X))
  have := Etale.of_comp s f
  exact IsOpenImmersion.of_flat_of_mono s

lemma section_eq (f : Y ⟶ X) [Etale f] (s : X ⟶ Y) (hs : s ≫ f = 𝟙 X)
    (g : Z ⟶ Y) (h : Set.range g ⊆ Set.range s) : g ≫ f ≫ s = g := by
  have := section_open f s hs
  let l := IsOpenImmersion.lift s g h
  have hl : l ≫ s = g := IsOpenImmersion.lift_fac _ _ _
  calc
    _ = (l ≫ s) ≫ f ≫ s := by rw [hl]
    _ = g := by rw [Category.assoc, ← Category.assoc s, hs, Category.id_comp, hl]


/-- A geometric lift is a section after base change to the geometric point. Its image point determines it because the section is an open immersion. -/
lemma finiteLifts (U : X.Etale) [IsFinite U.hom] (s : Point X Ω) :
    Finite (Lifts U.hom s) := by
  let f := pullback.snd U.hom s
  let d (t : Lifts U.hom s) := pullback.lift t.val (𝟙 _) (t.property.trans (Category.id_comp _).symm)
    (f := U.hom) (g := s)
  have hd (t) : d t ≫ f = 𝟙 _ := pullback.lift_snd _ _ _
  have := (f.finite_preimage_singleton default).fintype
  let e (t) : ↥(f ⁻¹' {default}) := ⟨d t default, Subsingleton.elim (f (d t default)) default⟩
  apply Finite.of_injective e
  intro a b h
  have H : Set.range (d a) ⊆ Set.range (d b) := by
    rintro _ ⟨z,rfl⟩
    rw [Subsingleton.elim z default]
    exact ⟨default,(congrArg Subtype.val h).symm⟩
  have q := section_eq f (d b) (hd b) (d a) H
  rw [← Category.assoc, hd, Category.id_comp] at q
  apply Subtype.ext
  exact ((pullback.lift_fst _ _ _ : d a ≫ pullback.fst U.hom s = a.val).symm.trans
    ((congrArg (fun k => k ≫ pullback.fst U.hom s) q.symm).trans (pullback.lift_fst _ _ _)))

/-- Successive fibre products simultaneously realize every geometric lift as a map from one pointed étale neighbourhood. -/
lemma realize (U : X.Etale) [IsFinite U.hom] (s : Point X Ω) :
    ∃ (V : X.Etale) (v : Point V.left Ω), v ≫ V.hom = s ∧
      ∀ i : Lifts U.hom s, ∃ a : V ⟶ U, v ≫ a.left = i.val := by
  classical
  have := finiteLifts U s
  let := Fintype.ofFinite (Lifts U.hom s)
  suffices ∀ S : Finset (Lifts U.hom s), ∃ (V : X.Etale) (v : Point V.left Ω), v ≫ V.hom = s ∧
      ∀ i ∈ S, ∃ a : V ⟶ U, v ≫ a.left = i.val by
    simpa using this Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨unitObj X,s,Category.comp_id _,by simp⟩
  | @insert i S _ ih =>
    obtain ⟨V,v,hv,h⟩ := ih
    let W : X.Etale := MorphismProperty.Over.mk ⊤ (pullback.fst U.hom V.hom ≫ U.hom) (by infer_instance)
    let a : W ⟶ U := MorphismProperty.Over.homMk (pullback.fst _ _) rfl
    let b : W ⟶ V := MorphismProperty.Over.homMk (pullback.snd _ _) pullback.condition.symm
    let w := pullback.lift i.val v (i.property.trans hv.symm)
    have ha : w ≫ a.left = i.val := pullback.lift_fst _ _ _
    have hb : w ≫ b.left = v := pullback.lift_snd _ _ _
    refine ⟨W,w,?_,fun j hj => ?_⟩
    · exact (Category.assoc w a.left U.hom).symm.trans
        ((congrArg (fun k => k ≫ U.hom) ha).trans i.property)
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact ⟨a,ha⟩
    obtain ⟨c,hc⟩ := h j hj
    exact ⟨b ≫ c,(Category.assoc w b.left c.left).symm.trans
      ((congrArg (fun k => k ≫ c.left) hb).trans hc)⟩


variable {I : Type u}

lemma good_open [Finite I] (f : Y ⟶ X) [Etale f] [IsFinite f] (d : I → (X ⟶ Y))
    (h : ∀ i, d i ≫ f = 𝟙 X) :
    IsOpen {y : Y | ∃! i, y ∈ Set.range (d i)} := by
  have ho (i) : IsOpen (Set.range (d i)) := by
    have := section_open f _ (h i)
    exact (d i).isOpenEmbedding.isOpen_range
  have hc (i) : IsClosed (Set.range (d i)) := by
    have : IsClosedImmersion (d i ≫ f) := by rw [h]; infer_instance
    have := IsClosedImmersion.of_comp (d i) f
    exact (d i).isClosedEmbedding.isClosed_range
  let bad (i : I) := ⋃ j : {j // j ≠ i}, Set.range (d j.val)
  have eq : {y : Y | ∃! i, y ∈ Set.range (d i)} =
      ⋃ i, Set.range (d i) \ bad i := by
    ext y
    constructor
    · rintro ⟨i,hi,hu⟩
      exact Set.mem_iUnion.mpr ⟨i,hi,fun hb => by
        obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hb
        exact j.property (hu j hj)⟩
    · intro hy
      obtain ⟨i,hi,hb⟩ := Set.mem_iUnion.mp hy
      exact ⟨i,hi,fun j hj => by
        by_contra ne
        exact hb (Set.mem_iUnion.mpr ⟨⟨j,ne⟩,hj⟩)⟩
  rw [eq]
  exact isOpen_iUnion fun i => (ho i).sdiff (isClosed_iUnion_of_finite fun j => hc j.val)

def graph {V U : X.Etale} (a : V ⟶ U) : V.left ⟶ pullback U.hom V.hom :=
  pullback.lift a.left (𝟙 _) ((MorphismProperty.Over.w a).trans (Category.id_comp _).symm)

lemma graph_snd {V U : X.Etale} (a : V ⟶ U) : graph a ≫ pullback.snd U.hom V.hom = 𝟙 _ :=
  pullback.lift_snd _ _ _

lemma graph_fst {V U : X.Etale} (a : V ⟶ U) : graph a ≫ pullback.fst U.hom V.hom = a.left :=
  pullback.lift_fst _ _ _

/-- Remove the finite projection of the closed locus where the graphs fail to cover exactly once. -/
lemma split_open {U V : X.Etale} [IsFinite U.hom] {s : Point X Ω} (v : Point V.left Ω)
    (hv : v ≫ V.hom = s) (a : Lifts U.hom s → (V ⟶ U)) (ha : ∀ i, v ≫ (a i).left = i.val) :
    ∃ D : V.left.Opens, v default ∈ D ∧ ∀ y : ↥(pullback U.hom V.hom),
      pullback.snd U.hom V.hom y ∈ D → ∃! i, y ∈ Set.range (graph (a i)) := by
  have := finiteLifts U s
  let f := pullback.snd U.hom V.hom
  let g := pullback.fst U.hom V.hom
  let d := fun i => graph (a i)
  have hd (i) : d i ≫ f = 𝟙 _ := graph_snd _
  have h := good_open f d hd
  refine ⟨⟨_, (f.isClosedMap _ h.isClosed_compl).isOpen_compl⟩, ?_, ?_⟩
  · rintro ⟨y,hy,he⟩
    obtain ⟨l,hl,hl'⟩ := Scheme.exists_fac_of_etale_of_isSepClosed f v y he
    let i : Lifts U.hom s := ⟨l ≫ g, by
      rw [Category.assoc, show g ≫ U.hom = f ≫ V.hom from pullback.condition,
        ← Category.assoc, hl, hv]⟩
    have e : v ≫ d i = l := by
      apply pullback.hom_ext
      · rw [Category.assoc, graph_fst, ha]
      · rw [Category.assoc, hd, Category.comp_id, hl]
    apply hy
    refine ⟨i, ⟨v default,(congrArg (fun k : Spec (.of Ω) ⟶ pullback U.hom V.hom =>
      k default) e).trans hl'⟩, fun j hj => ?_⟩
    have heq := section_eq f _ (hd j) l (by
      rintro _ ⟨z,rfl⟩
      rwa [Subsingleton.elim z default, hl'])
    rw [← Category.assoc,hl] at heq
    apply Subtype.ext
    change j.val = l ≫ g
    rw [← ha, ← heq, Category.assoc, graph_fst]
  · intro y hy
    exact Classical.byContradiction fun hn => hy ⟨y,hn,rfl⟩


lemma cover_of_hit {U : X.Etale} (S : Sieve U)
    (h : ∀ x : U.left, ∃ (V : X.Etale) (p : V ⟶ U) (y : V.left), p.left y = x ∧ S p) :
    S ∈ X.smallEtaleTopology U := by
  choose V p y hy hp using h
  apply X.smallEtaleTopology.superset_covering (S := Sieve.ofArrows V p)
  · intro W g hg
    obtain ⟨i,b,rfl⟩ := (Sieve.mem_ofArrows_iff _ _ _).mp hg
    exact S.downward_closed (hp i) b
  · rw [Scheme.ofArrows_mem_smallEtaleTopology_iff]
    exact Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ⟨x, y x,hy x⟩

/-- Restriction commutes with sheafification by uniqueness of left adjoints. -/
def resSheafify (V : X.Etale) (P : X.Etaleᵒᵖ ⥤ ModuleCat.{u} R) :
    (res R V).obj ((presheafToSheaf X.smallEtaleTopology _).obj P) ≅
      (presheafToSheaf V.left.smallEtaleTopology _).obj ((post V.hom).op ⋙ P) := by
  let adj : post V.hom ⊣ change V.hom := MorphismProperty.Over.mapPullbackAdj (@Etale) ⊤ V.hom V.prop trivial
  have : (post V.hom).IsContinuous V.left.smallEtaleTopology X.smallEtaleTopology :=
    GeoVolumeTwo.EtaImages.continuity.2 _
  have : (change V.hom).IsContinuous X.smallEtaleTopology V.left.smallEtaleTopology :=
    GeoVolumeTwo.EtaImages.continuity.1 _
  let b : res R V ⊣ direct (ModuleCat.{u} R) GeoVolumeTwo.EtaImages.continuity.1 V.hom :=
    adj.sheafPushforwardContinuous V.left.smallEtaleTopology X.smallEtaleTopology
  exact (Adjunction.leftAdjointUniq
    ((sheafificationAdjunction _ _).comp b)
    ((adj.op.whiskerLeft _).comp (sheafificationAdjunction V.left.smallEtaleTopology _))).app P

lemma freeIso (U V : X.Etale)
    (k : (Functor.const V.left.Etaleᵒᵖ).obj I ⟶ (post V.hom).op ⋙ yoneda.obj U)
    (hk : V.left.smallEtaleTopology.W k) :
    Nonempty (sl V (free R U) ≅ sl V (con X ((ModuleCat.free R).obj I))) := by
  have := Sheaf.preservesSheafification_of_adjunction V.left.smallEtaleTopology (ModuleCat.adj R)
  have hw := V.left.smallEtaleTopology.W_of_preservesSheafification (ModuleCat.free R) k hk
  rw [GrothendieckTopology.W_iff] at hw
  exact ⟨backward ((resSheafify V (yoneda.obj U ⋙ ModuleCat.free R)) ≪≫
    (asIso ((presheafToSheaf V.left.smallEtaleTopology _).map
      (Functor.whiskerRight k (ModuleCat.free R)))).symm ≪≫
    (presheafToSheaf V.left.smallEtaleTopology _).mapIso (NatIso.ofComponents (G := (post V.hom).op ⋙ (Functor.const X.Etaleᵒᵖ).obj ((ModuleCat.free R).obj I)) (fun _ => Iso.refl _) (by
      intros; simp)) ≪≫
    (resSheafify V ((Functor.const _).obj ((ModuleCat.free R).obj I))).symm)⟩


variable {U V T : X.Etale}

def proj (T : X.Etale) (W : T.left.Etale) : (post T.hom).obj W ⟶ T :=
  MorphismProperty.Over.homMk W.hom rfl

def labels (p : T ⟶ V) (a : I → (V ⟶ U)) :
    (Functor.const T.left.Etaleᵒᵖ).obj I ⟶ (post T.hom).op ⋙ yoneda.obj U where
  app W := ↾fun i => proj T W.unop ≫ p ≫ a i
  naturality W Z f := by
    ext i
    apply (Scheme.Etale.forget X ⋙ Over.forget X).map_injective
    change Z.unop.hom ≫ p.left ≫ (a i).left =
      f.unop.left ≫ W.unop.hom ≫ p.left ≫ (a i).left
    exact (congrArg (fun k => k ≫ p.left ≫ (a i).left) (MorphismProperty.Over.w f.unop).symm).trans (Category.assoc _ _ _)

def pairMap {W : X.Etale} (b : W ⟶ U) (c : W ⟶ V) :
    W.left ⟶ pullback U.hom V.hom :=
  pullback.lift b.left c.left ((MorphismProperty.Over.w b).trans (MorphismProperty.Over.w c).symm)

lemma pairLabel {W : X.Etale} (c : W ⟶ V) (a : V ⟶ U) :
    pairMap (c ≫ a) c = c.left ≫ graph a := by
  apply pullback.hom_ext
  · rw [Category.assoc,graph_fst]; exact pullback.lift_fst _ _ _
  · rw [Category.assoc,graph_snd,Category.comp_id]; exact pullback.lift_snd _ _ _

lemma label_inj (p : T ⟶ V) (a : I → (V ⟶ U))
    (h : ∀ y : ↥(pullback U.hom V.hom), pullback.snd U.hom V.hom y ∈ Set.range p.left →
      ∃! i, y ∈ Set.range (graph (a i))) :
    Presheaf.IsLocallyInjective T.left.smallEtaleTopology (labels p a) := by
  constructor
  intro W i j e
  apply cover_of_hit
  intro x
  refine ⟨_,𝟙 _,x,rfl,?_⟩
  let c := proj T W.unop ≫ p
  change c ≫ a i = c ≫ a j at e
  let l := pairMap (c ≫ a i) c
  have hl : l ≫ pullback.snd U.hom V.hom = c.left := pullback.lift_snd _ _ _
  apply (h (l x) ⟨W.unop.hom x, congrArg (fun k : W.unop.left ⟶ V.left => k x) hl.symm⟩).unique
  · exact ⟨c.left x,congrArg (fun k : W.unop.left ⟶ pullback U.hom V.hom => k x)
      (pairLabel c (a i)).symm⟩
  · exact ⟨c.left x,congrArg (fun k : W.unop.left ⟶ pullback U.hom V.hom => k x)
      (by change _ = pairMap (c ≫ a i) c; rw [e,pairLabel])⟩


/-- A map to the finite étale scheme factors locally through one of the sections by pulling back its open graph. -/
lemma label_surj (p : T ⟶ V) (a : I → (V ⟶ U))
    (h : ∀ y : ↥(pullback U.hom V.hom), pullback.snd U.hom V.hom y ∈ Set.range p.left →
      ∃! i, y ∈ Set.range (graph (a i))) :
    Presheaf.IsLocallySurjective T.left.smallEtaleTopology (labels p a) := by
  constructor
  intro W b
  apply cover_of_hit
  intro x
  let c := proj T W ≫ p
  let l := pairMap b c
  let f := pullback.snd U.hom V.hom
  let g := pullback.fst U.hom V.hom
  have hl : l ≫ f = c.left := pullback.lift_snd _ _ _
  have hg : l ≫ g = b.left := pullback.lift_fst _ _ _
  obtain ⟨i,hi,_⟩ := h (l x) ⟨W.hom x, congrArg (fun k : W.left ⟶ V.left => k x) hl.symm⟩
  have := section_open f _ (graph_snd (a i))
  let D : W.left.Opens := ⟨l ⁻¹' Set.range (graph (a i)),
    (graph (a i)).isOpenEmbedding.isOpen_range.preimage l.continuous⟩
  let W' : T.left.Etale := MorphismProperty.Over.mk ⊤ (D.ι ≫ W.hom) (by infer_instance)
  let q : W' ⟶ W := MorphismProperty.Over.homMk D.ι rfl
  refine ⟨W',q,⟨x,hi⟩,rfl,i,?_⟩
  have eq := section_eq f _ (graph_snd (a i)) (D.ι ≫ l) (by
    rintro _ ⟨z,rfl⟩
    exact z.property)
  have he := congrArg (fun k => k ≫ g) eq
  simp only [Category.assoc, show graph (a i) ≫ g = _ from graph_fst (a i), hg] at he
  rw [← Category.assoc l,hl] at he
  apply (Scheme.Etale.forget X ⋙ Over.forget X).map_injective
  change (D.ι ≫ W.hom) ≫ p.left ≫ (a i).left = D.ι ≫ b.left
  exact (Category.assoc _ _ _).trans
    ((congrArg (fun k => D.ι ≫ k) (Category.assoc W.hom p.left (a i).left).symm).trans he)

lemma free_point (R : Type u) [CommRing R] [Finite R] (U : X.Etale) [IsFinite U.hom]
    (s : Point X Ω) :
    ∃ (T : X.Etale) (y : T.left), T.hom y = s default ∧
      ∃ A : ModuleCat.{u} R, Finite A ∧ Nonempty (sl T (free R U) ≅ sl T (con X A)) := by
  obtain ⟨V,v,hv,hs⟩ := realize U s
  choose a ha using hs
  obtain ⟨D,hD,hd⟩ := split_open v hv a ha
  let T : X.Etale := MorphismProperty.Over.mk ⊤ (D.ι ≫ V.hom) (by infer_instance)
  let p : T ⟶ V := MorphismProperty.Over.homMk D.ι rfl
  have h : ∀ y : ↥(pullback U.hom V.hom), pullback.snd U.hom V.hom y ∈ Set.range p.left →
      ∃! i, y ∈ Set.range (graph (a i)) := by
    change ∀ y, _ ∈ Set.range D.ι → _
    rw [D.range_ι]
    exact hd
  have := finiteLifts U s
  refine ⟨T,⟨v default,hD⟩,congrArg (fun k : Spec (.of Ω) ⟶ X => k default) hv,
    (ModuleCat.free R).obj (Lifts U.hom s),?_,freeIso U T (labels p a) ?_⟩
  · change Finite (Lifts U.hom s →₀ R)
    exact Finite.of_injective _ Finsupp.equivFunOnFinite.injective
  · exact (T.left.smallEtaleTopology.W_iff_isLocallyBijective _).mpr
      ⟨label_inj p a h,label_surj p a h⟩

theorem of_free : Specs.GeoVolumeTwo.EtaPresLocalSystems.freeType.{u} := by
  intro X _ R _ _ U _ x
  let s := (Scheme.SpecToEquivOfField (SeparableClosure (X.residueField x)) X).symm
    ⟨x, CommRingCat.ofHom (algebraMap (X.residueField x) _)⟩
  have hs : s default = x := by simp [s]
  obtain ⟨T,y,hy,h⟩ := free_point R U s
  exact ⟨T,y,hy.trans hs,h⟩

end GeoVolumeTwo.EtaPresLocalSystems

