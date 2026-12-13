import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ETAA02
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaCurveLocalSystem
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaCurveStrata
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaInseparable
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ReducedClosedSubschemes
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FieldExtensionDimension
import Mathlib.CategoryTheory.Filtered.Connected
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Colim

open AlgebraicGeometry CategoryTheory Limits GeoVolumeTwo.Etale
open GeoVolumeTwo.Etale.Derived GeoVolumeTwo.EtaCurveLocalSystem
open SchemeFoundations.SmoothDimensionStrata
open private smoothOfConstantRank from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothDimensionStrata

universe u
noncomputable section
namespace GeoVolumeTwo.ETAA02
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
section
variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of k)) [IsProper p]
    (K : Type u) [Field K] [IsAlgClosed K] [Algebra k K]
    {c : continuousChange.{u}} (s : Derived.System AddCommGrpCat.{u} c)
    (hf : IsIso (comparison (Slice.sectionsIso AddCommGrpCat.{u} c
      (pullback.fst p (QC.specMap (k := k) K)))))

include p in
/-- On a connected smooth open the unique component determines the relative dimension. -/
lemma smoothOpen {U : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] [ConnectedSpace U]
    (dim : topologicalKrullDim U = 1) [Smooth (j ≫ p)] : IsSmoothCurve (j ≫ p) := by
  have : AlgebraicGeometry.IsNoetherian X := {
    toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian p
    toCompactSpace := QuasiCompact.compactSpace_of_compactSpace p }
  have : QuasiCompact j := by infer_instance
  refine ⟨⟨inferInstance,inferInstance,?_⟩,smoothOfConstantRank _ _ ?_⟩
  · intro C hC
    obtain ⟨V,e,h,_,_⟩ := (integralComponents (j ≫ p)).2 C hC
    rw [h.eq_univ hC.1.nonempty]
    exact (IsHomeomorph.topologicalKrullDim_eq _ (Homeomorph.Set.univ U).isHomeomorph).trans dim
  · intro x
    obtain ⟨V,e,h,_,hd⟩ := (integralComponents (j ≫ p)).2 _
      (irreducibleComponent_mem_irreducibleComponents x)
    let i := (Homeomorph.setCongr (e.trans (h.eq_univ ⟨x,mem_irreducibleComponent⟩))).trans
      (Homeomorph.Set.univ U)
    have he := (hd x mem_irreducibleComponent).symm.trans
      ((IsHomeomorph.topologicalKrullDim_eq _ i.isHomeomorph).trans dim)
    exact_mod_cast he

/-- Induct on the extension closure of finite support and extension by zero. -/
lemma pieces (hd : HasDimensionAtMostOne X) {F : AbSheaf X} (h : CurvePieces p F) :
    compares s (pullback.fst p (QC.specMap (k := k) K)) hf F := by
  induction h with
  | @points F h =>
    obtain ⟨Z,hZ,hc,hs⟩ := h
    have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace p
    refine compares_finite_support s ETA03.groups p hf Z hZ ?_ F ?_
    · have hcl := (hZ.inter_of_left (closedPoints X)).isClosed_biUnion
        (fun x hx => (show IsClosed ({x} : Set X) from hx.2))
      rw [Set.biUnion_of_singleton] at hcl
      have e := closure_inter_closedPoints hc
      rw [hcl.closure_eq] at e
      exact fun x hx => (show x ∈ Z ∩ closedPoints X from e.symm ▸ hx).2
    · intro Ω _ _ a ha
      apply (hs Ω a).2
      rw [Set.disjoint_left]
      rintro _ ⟨z,rfl⟩
      rwa [Subsingleton.elim z default]
  | curve U j dim sm L lc l hl kill e =>
    exact compares_of_iso s _ hf e
      (fun n => EtaCurveLocalSystem.restriction p hd j (smoothOpen p j dim) K l hl L lc kill n s hf)
  | extension S h _ _ h₁ h₃ => exact (compares_shortExact s _ hf h).2.1 h₁ h₃

/-- Finite base change identifies the adjunction unit on all stalks,
since every geometric point lifts through the reduction. -/
lemma bounded (hd : HasDimensionAtMostOne X) (F : AbSheaf X)
    (hc : constructibleAb F) (hb : boundedAb F) :
    compares s (pullback.fst p (QC.specMap (k := k) K)) hf F := by
  let i := X.nilradical.subschemeι
  have hr := SchemeFoundations.ReducedClosedSubschemes.reduction_properties X
  have : AlgebraicGeometry.IsReduced X.nilradical.subscheme := hr.1
  have : Surjective i := by
    obtain ⟨e,he⟩ := hr.2.2
    refine ⟨fun x => ?_⟩
    obtain ⟨y,rfl⟩ := e.surjective x
    exact ⟨y,(he y).symm⟩
  let a := (s.adj i).unit.app F
  have h (Ω : Type u) [Field Ω] [IsSepClosed Ω] (x : Point X Ω) :
      IsIso ((stalkAb x).map a) := by
    obtain ⟨y,hy⟩ := EtaCurveStrata.immersionLift x i (i.surjective (x default))
    exact isoAtLift a i (restrictUnit s i ETA03.groups F) x y hy
  have : Mono a := monoOfStalks a (fun Ω _ _ x => by have := h Ω x; infer_instance)
  have : Epi a := epiOfStalks a (fun Ω _ _ x => by have := h Ω x; infer_instance)
  have : IsIso a := isIso_of_mono_of_epi _
  refine compares_of_iso s _ hf (asIso a) ?_
  refine compares_finite_over s p _ hf ETA03.groups i _ (fun hi => ?_)
  exact pieces (i ≫ p) K s hi (i.isEmbedding.isInducing.topologicalKrullDim_le.trans hd)
    (EtaCurveStrata.reduction k X p hd F hc hb _ i)
end

section
variable {C D : Type*} [Category* C] [Category* D]

lemma isoAtColimit {J : Type u} [Category.{u} J] {A : J ⥤ C} {t : Cocone A}
    (ht : IsColimit t) {L R : C ⥤ D} (a : L ⟶ R) [PreservesColimit A L]
    [PreservesColimit A R] (h : ∀ j, IsIso (a.app (A.obj j))) : IsIso (a.app t.pt) := by
  let b := Functor.whiskerLeft A a
  have : ∀ j, IsIso (b.app j) := h
  have : IsIso b := NatIso.isIso_of_isIso_app b
  let u := isColimitOfPreserves L ht
  let v := (IsColimit.precomposeHomEquiv (asIso b) (R.mapCocone t)).symm
    (isColimitOfPreserves R ht)
  have e : a.app t.pt = u.desc ((Cocone.precompose (asIso b).hom).obj (R.mapCocone t)) := by
    apply u.hom_ext
    intro j
    rw [u.fac ((Cocone.precompose (asIso b).hom).obj (R.mapCocone t))]
    exact a.naturality (t.ι.app j)
  rw [e]
  exact (u.nonempty_isColimit_iff_isIso_desc).mp ⟨v⟩

/-- A directed family of jointly epimorphic subobjects presents its ambient object
as a small filtered colimit. Exactness gives monicity of the colimit arrow. -/
lemma isoAtUnion [Abelian C] [IsGrothendieckAbelian.{u} C] {L R : C ⥤ D} (a : L ⟶ R)
    [PreservesFilteredColimitsOfSize.{u,u} L] [PreservesFilteredColimitsOfSize.{u,u} R]
    {F : C} (S : Set (Subobject F)) (hn : S.Nonempty) (hd : DirectedOn (· ≤ ·) S)
    (he : ∀ (G : C) (f g : F ⟶ G), (∀ i ∈ S, i.arrow ≫ f = i.arrow ≫ g) → f = g)
    (h : ∀ i ∈ S, IsIso (a.app (i : C))) : IsIso (a.app F) := by
  letI : HasColimitsOfSize.{u,u} C := IsGrothendieckAbelian.hasColimits _
  let J := Shrink.{u} S
  let e : J ≃ S := (equivShrink S).symm
  letI : Preorder J := Preorder.lift e
  have : Nonempty J := ⟨e.symm (Classical.choice hn.to_subtype)⟩
  have : IsDirectedOrder J := ⟨fun i j => by
    obtain ⟨k,hk,hi,hj⟩ := hd _ (e i).2 _ (e j).2
    obtain ⟨l,hl⟩ := e.surjective ⟨k,hk⟩
    exact ⟨l,show e i ≤ e l from hl.symm ▸ hi,show e j ≤ e l from hl.symm ▸ hj⟩⟩
  have : IsFiltered J := inferInstance
  have : CategoryTheory.IsConnected J := IsFiltered.isConnected _
  let A : J ⥤ C := (show Monotone (fun j => (e j).val) from fun _ _ h => h).functor ⋙
    Subobject.underlying
  let t : Cocone A := ⟨F, { app j := (e j).val.arrow
                            naturality i j f := by
                              erw [Category.comp_id]
                              exact Subobject.ofLE_arrow (show (e i).val ≤ (e j).val from (show i ≤ j from leOfHom f)) }⟩
  have : ∀ j, Mono (t.ι.app j) := fun j => inferInstanceAs (Mono (e j).val.arrow)
  have : Mono t.ι := NatTrans.mono_of_mono_app _
  let b := (colimit.isColimit A).desc t
  have : Mono b := colim.map_mono' t.ι (colimit.isColimit A) (isColimitConstCocone J F)
    b (by intro j; rw [(colimit.isColimit A).fac]; exact (Category.comp_id _).symm)
  have : Epi b := ⟨by
    intro G f g eq
    apply he
    intro i hi
    obtain ⟨j,hj⟩ := e.surjective ⟨i,hi⟩
    have eq' := congrArg (fun z => (colimit.cocone A).ι.app j ≫ z) eq
    simp only [b, IsColimit.fac_assoc] at eq'
    change (e j).val.arrow ≫ f = (e j).val.arrow ≫ g at eq'
    rw [hj] at eq'
    exact eq'⟩
  have : IsIso b := isIso_of_mono_of_epi _
  exact isoAtColimit ((colimit.isColimit A).ofPointIso (t := t)) a (fun j => h _ (e j).2)
end

section
open GeoVolumeTwo.FiniteSite GeoVolumeTwo.Continuity GeoVolumeTwo.Etale.Slice Opposite
variable {X : Scheme.{u}} {J : Type u} [Category.{u} J] (c : continuousChange.{u})

abbrev idPush (F : AbSheaf X) := (EtaImages.directId AddCommGrpCat.{u} c X).inv.app F

lemma idPushComp {F G : AbSheaf X} (f : F ⟶ G) :
    idPush c F ≫ (direct AddCommGrpCat.{u} c (𝟙 X)).map (f ≫ idPush c G) ≫
      (directComp AddCommGrpCat.{u} c (𝟙 X) (𝟙 X) (𝟙 X) (Category.id_comp _).symm).hom.app G =
    f ≫ idPush c G := by
  let R := direct AddCommGrpCat.{u} c (𝟙 X)
  have e := NatTrans.congr_app (EtaImages.directUnits AddCommGrpCat.{u} c (𝟙 X)).2 G
  simp only [NatTrans.comp_app, Functor.rightUnitor_inv_app, Functor.whiskerLeft_app,
    Category.id_comp] at e
  unfold idPush
  rw [← Category.assoc, ← NatTrans.naturality, ← e, Category.assoc, Iso.inv_hom_id_app]
  exact Category.comp_id _
lemma idPushAny {F G : AbSheaf X} (f : F ⟶ (direct AddCommGrpCat.{u} c (𝟙 X)).obj G) :
    idPush c F ≫ (direct AddCommGrpCat.{u} c (𝟙 X)).map f ≫
      (directComp AddCommGrpCat.{u} c (𝟙 X) (𝟙 X) (𝟙 X) (Category.id_comp _).symm).hom.app G =
    f := by
  let e := EtaImages.directId AddCommGrpCat.{u} c X
  have v := idPushComp c (G := G) (f ≫ e.hom.app G)
  have h : (f ≫ e.hom.app G) ≫ idPush c G = f := by
    rw [Category.assoc,show e.hom.app G ≫ idPush c G = 𝟙 _ from e.hom_inv_id_app G, Category.comp_id]
  rwa [h] at v

abbrev schemeDiagram (X : Scheme.{u}) (J : Type u) [Category.{u} J] :=
  (Functor.const Jᵒᵖ).obj X

/-- View a diagram of sheaves as a system over the constant diagram of schemes. -/
def fixed (A : J ⥤ AbSheaf X) :
    FiniteSite.System (schemeDiagram X J) AddCommGrpCat.{u} c where
  F j := A.obj j.unop
  tr a := A.map a.unop ≫ idPush c _
  unit i U := by
    rw [unop_id, A.map_id, Category.id_comp]
    simp only [idPush, EtaImages.directId, Functor.sheafPushforwardContinuousId',
      Functor.sheafPushforwardContinuousId, Iso.trans_inv, Iso.refl_inv, NatTrans.id_app,
      NatTrans.comp_app]
    erw [Category.id_comp]
    rfl
  comp a b := by
    rw [unop_comp,A.map_comp,Category.assoc,Category.assoc]
    exact congrArg (A.map a.unop ≫ ·) (idPushComp c (A.map b.unop)).symm

variable {A : J ⥤ AbSheaf X} (t : Cocone A)
def fixedLegs : Legs (fixed c A) (constCone Jᵒᵖ X) t.pt :=
  fun j => t.ι.app j.unop ≫ idPush c _

lemma fixedColim (ht : IsColimit t) : ColimitSheaf (fixed c A) (constCone Jᵒᵖ X) (fixedLegs c t) := by
  constructor
  · intro i j a
    change t.ι.app i.unop ≫ idPush c _ = (A.map a.unop ≫ idPush c _) ≫ _
    rw [Category.assoc, ← t.w a.unop, Category.assoc]
    exact congrArg (A.map a.unop ≫ ·) (idPushComp c (t.ι.app j.unop)).symm
  intro H m hm
  let e := EtaImages.directId AddCommGrpCat.{u} c X
  let u : Cocone A := ⟨H,{app j := m (op j) ≫ e.hom.app H
                          naturality i j a := by
                            have w := hm a.op
                            change m (op i) = (A.map a ≫ idPush c _) ≫ _ at w
                            rw [Category.assoc] at w
                            have v := idPushAny c (X := X) (G := H) (F := A.obj j) (m (op j))
                            erw [Category.comp_id,w, v, Category.assoc]}⟩
  have eq (f : t.pt ⟶ H) (i : Jᵒᵖ) :
      fixedLegs c t i ≫ (direct AddCommGrpCat.{u} c (𝟙 X)).map f = m i ↔
        t.ι.app i.unop ≫ f = u.ι.app i.unop := by
    change (t.ι.app i.unop ≫ e.inv.app _) ≫ _ = m i ↔ _ = m i ≫ e.hom.app H
    rw [Category.assoc, ← e.inv.naturality, ← Category.assoc]
    exact Iso.comp_inv_eq (e.app H)
  exact ⟨ht.desc u, fun i => (eq _ i).mpr (ht.fac u _),
    fun f hf => ht.uniq u f (fun j => (eq f (op j)).mp (hf _))⟩

abbrev valueH (X : Scheme.{u}) (n : ℕ) :=
  classes AddCommGrpCat.{u} X n ⋙ atObject AddCommGrpCat.{u} (identityObject X)

variable {c} (P : Pull AddCommGrpCat.{u} c) (n : ℕ)

abbrev atId {F G : AbSheaf X} (f : F ⟶ G) :=
  along P (p := 𝟙 X) (H := G) (f ≫ idPush c G) (identityObject X) (overIdentity (𝟙 X)).inv n

/-- Normalize the restriction along the identity using naturality in the target sheaf. -/
lemma atId_eq {F G : AbSheaf X} (f : F ⟶ G) (h : atId P n (𝟙 F) = 𝟙 _) :
    atId P n f = (valueH X n).map f := by
  have e := P.natural (p := 𝟙 X) (G := F) (G' := G) (𝟙 F ≫ idPush c F)
    (f ≫ idPush c G) (𝟙 F) f (by
      rw [Category.id_comp,Category.id_comp]
      exact (EtaImages.directId _ c X).inv.naturality f) n
  rw [CategoryTheory.Functor.map_id, Category.id_comp] at e
  unfold atId along at *
  rw [e,NatTrans.comp_app,Category.assoc]
  rw [Functor.whiskerLeft_app]
  have q := ((classes AddCommGrpCat.{u} X n).map f).naturality (overIdentity (𝟙 X)).inv.op
  refine (congrArg (fun z => (P.map (p := 𝟙 X) (G := F) (𝟙 F ≫ idPush c F) n).app
    (op (identityObject X)) ≫ z) q.symm).trans ?_
  rw [← Category.assoc, h, Category.id_comp]
  rfl

lemma fixedUniversal (h : Continuity.global P (fixed c A) (constCone Jᵒᵖ X) (fixedLegs c t) n) :
    Nonempty (IsColimit ((valueH X n).mapCocone t)) := by
  have hi (j : J) : atId P n (𝟙 (A.obj j)) = 𝟙 _ := by
    have e : atId P n (A.map (𝟙 j)) = 𝟙 _ := h.1 (op j)
    rwa [A.map_id] at e
  have ht (B : AddCommGrpCat.{u})
      (m : ∀ j, (valueH X n).obj (A.obj j) ⟶ B)
      (w : ∀ {i j} (a : i ⟶ j), (valueH X n).map (A.map a) ≫ m j = m i) :
      ∃! g : (valueH X n).obj t.pt ⟶ B, ∀ j, (valueH X n).map (t.ι.app j) ≫ g = m j := by
    have hv (i j : Jᵒᵖ) (a : j ⟶ i) :
        atId P n (A.map a.unop) ≫ m j.unop = m i.unop := by
      rw [atId_eq P n _ (hi _),w]
    obtain ⟨g,hg,hu⟩ := h.2.2.2 B (fun j => m j.unop) (fun {i j} a => hv i j a)
    refine ⟨g,fun j => ?_,fun f hf => hu f ?_⟩
    · rw [← atId_eq P n _ (hi _)]
      exact hg (op j)
    · intro j
      change atId P n (t.ι.app j.unop) ≫ f = _
      rw [atId_eq P n _ (hi _),hf]
  let d (u : Cocone (A ⋙ valueH X n)) := ht u.pt u.ι.app (fun a => u.w a)
  exact ⟨⟨fun u => (d u).choose,fun u j => (d u).choose_spec.1 j,
    fun u f hf => (d u).choose_spec.2 f hf⟩⟩

/-- Apply continuity to the constant scheme and identify evaluation at the
terminal object with the right derived functors of global sections. -/
lemma continuousH (cont : Specs.GeoVolumeTwo.ETAA08.groups.{u}) (X : Scheme.{u})
    [CompactSpace X] [QuasiSeparatedSpace X] (n : ℕ) :
    PreservesFilteredColimitsOfSize.{u,u} (H AddCommGrpCat.{u} X n) := by
  let c : continuousChange.{u} := EtaImages.continuity.{u}.1
  obtain ⟨P,hP⟩ := cont c
  constructor
  intro J _ _
  have : CategoryTheory.IsConnected Jᵒᵖ := IsCofiltered.isConnected _
  have : ∀ {i j : Jᵒᵖ} (a : i ⟶ j), IsAffineHom ((schemeDiagram X J).map a) :=
    fun _ => inferInstanceAs (IsAffineHom (𝟙 X))
  have : ∀ i, CompactSpace ((schemeDiagram X J).obj i) := fun _ => inferInstanceAs (CompactSpace X)
  have : ∀ i, QuasiSeparatedSpace ((schemeDiagram X J).obj i) :=
    fun _ => inferInstanceAs (QuasiSeparatedSpace X)
  have hv : PreservesColimitsOfShape J (valueH X n) := by
    constructor
    intro A
    constructor
    intro t ht
    exact fixedUniversal t P n (((hP _ _ (isLimitConstCone Jᵒᵖ X)
      (fixed c A)).2 _ _ (fixedColim c t ht) n).1)
  exact preservesColimitsOfShape_of_natIso
    (EtaSlice.higherPost (inclusion AddCommGrpCat.{u} X)
      (atObject AddCommGrpCat.{u} (identityObject X)) n).symm
end
open DerivedCategory.Plus
section
variable {B C D E : Type*} [Category* B] [Category* C] [Category* D] [Category* E]
  {L : B ⥤ C} {R : C ⥤ B} {M : B ⥤ D} {S : D ⥤ B}

/-- Transport invertibility of the unit along an isomorphism of right adjoints. -/
lemma unitIsoIff (a : L ⊣ R) {L' : B ⥤ C} {R' : C ⥤ B} (b : L' ⊣ R')
    (e : R ≅ R') (G : B ⥤ E) (F : B) :
    IsIso (G.map (a.unit.app F)) ↔ IsIso (G.map (b.unit.app F)) := by
  let i := (conjugateIsoEquiv a b).symm e
  have w : a.unit.app F ≫ e.hom.app (L.obj F) = b.unit.app F ≫ R'.map (i.hom.app F) :=
    unit_conjugateEquiv_symm a b e.hom F
  have h := congrArg G.map w
  rw [Functor.map_comp,Functor.map_comp] at h
  rw [← isIso_comp_right_iff _ (G.map (e.hom.app (L.obj F))),h,isIso_comp_right_iff]
end

variable {X Y Z : Scheme.{u}} {c : continuousChange.{u}} (s : Derived.System AddCommGrpCat.{u} c)

def good (f : Y ⟶ X) (F : AbSheaf X) : Prop :=
  IsIso ((RGamma AddCommGrpCat.{u} X).map ((s.derivedAdj f).unit.app (Low.one F)))

lemma goodComp (f : Y ⟶ X) (g : Z ⟶ Y) (h : Z ⟶ X) (w : h = g ≫ f) (F : AbSheaf X) :
    good s h F ↔ IsIso ((RGamma AddCommGrpCat.{u} X).map ((s.derivedAdj f).unit.app (Low.one F)) ≫
      (push AddCommGrpCat.{u} c f ⋙ RGamma AddCommGrpCat.{u} X).map
        ((s.derivedAdj g).unit.app ((s.pull f).obj (Low.one F)))) := by
  unfold good
  have := s.add f
  have := s.add g
  have := s.add h
  rw [unitIsoIff (s.derivedAdj h) ((s.derivedAdj f).comp (s.derivedAdj g)) (s.comp g f h w).symm,
    Adjunction.comp_unit_app,Functor.map_comp]
  rfl

lemma isoAppIff {B C : Type*} [Category* B] [Category* C] {L R : B ⥤ C}
    (a : L ⟶ R) {x y : B} (e : x ≅ y) : IsIso (a.app x) ↔ IsIso (a.app y) := by
  rw [← isIso_comp_right_iff _ (R.map e.hom), ← a.naturality, isIso_comp_left_iff]

/-- When the second restriction is an isomorphism, the composite tests the first. -/
lemma goodTower (f : Y ⟶ X) (g : Z ⟶ Y) (h : Z ⟶ X) (w : h = g ≫ f) (F : AbSheaf X)
    (hg : good s g ((inverseImage AddCommGrpCat.{u} f).obj F)) :
    good s h F ↔ good s f F := by
  have := s.add f
  have := s.add g
  have := s.inj f
  have := (GeoVolumeTwo.EtaDerived.compIso (Slice.sectionsIso AddCommGrpCat.{u} c f)).1
  have hi : IsIso ((push AddCommGrpCat.{u} c f ⋙ RGamma AddCommGrpCat.{u} X).map
        ((s.derivedAdj g).unit.app ((s.pull f).obj (Low.one F)))) := by
    apply (NatIso.isIso_map_iff (asIso (comparison (Slice.sectionsIso AddCommGrpCat.{u} c f))) _).mp
    exact (isoAppIff (Functor.whiskerRight (s.derivedAdj g).unit (RGamma AddCommGrpCat.{u} Y))
      (Low.pullOne s f F)).mpr hg
  rw [goodComp s f g h w, isIso_comp_right_iff]
  rfl

lemma towerPullback {S T W : Scheme.{u}} (p : X ⟶ S) (a : T ⟶ S) (b : W ⟶ T)
    (t : W ⟶ S) (w : t = b ≫ a) (F : AbSheaf X)
    (iso : ∀ {A B : Scheme.{u}} (i : A ⟶ B) [IsIso i] (M : AbSheaf B), good s i M)
    (hb : good s (pullback.fst (pullback.snd p a) b)
      ((inverseImage AddCommGrpCat.{u} (pullback.fst p a)).obj F)) :
    good s (pullback.fst p t) F ↔ good s (pullback.fst p a) F := by
  subst t
  have sq := (IsPullback.of_hasPullback (pullback.snd p a) b).paste_horiz
    (IsPullback.of_hasPullback p a)
  exact (goodTower s _ sq.isoPullback.hom _ sq.isoPullback_hom_fst.symm F
    (iso _ _)).symm.trans (goodTower s _ _ _ rfl F hb)

lemma goodEquiv (f : Y ⟶ X) [(direct AddCommGrpCat.{u} c f).IsEquivalence]
    (F : AbSheaf X) : good s f F := by
  have := s.add f
  have := GeoVolumeTwo.EtaDerived.exactUnit (direct AddCommGrpCat.{u} c f)
  have := (s.law f).1
  let a := (s.adj f).unit
  have : IsIso a := inferInstanceAs (IsIso (s.adj f).unit)
  have ha : IsIso (a.mapCochainComplexPlus.app (Low.stalkComplex F)) := by
    refine ⟨⟨(inv a).mapCochainComplexPlus.app _, ?_, ?_⟩⟩ <;>
      rw [← NatTrans.comp_app, ← NatTrans.mapCochainComplexPlus_comp] <;>
      simp [NatTrans.mapCochainComplexPlus_id]
  unfold good
  change IsIso ((RGamma AddCommGrpCat.{u} X).map
    ((s.derivedAdj f).unit.app (Q.obj (Low.stalkComplex F))))
  rw [← GeoVolumeTwo.EtaSlice.unitLaw (s.adj f) (s.derivedAdj f) (s.law f)]
  infer_instance

lemma torsionPull (f : Y ⟶ X) (F : AbSheaf X) (ht : torsionAb F) :
    torsionAb ((inverseImage AddCommGrpCat.{u} f).obj F) := by
  intro Ω _ _ t x
  obtain ⟨e⟩ := (GeoVolumeTwo.EtaImages.groups.1.2.1 f).2.2 Ω t
  let i := e.app F
  obtain ⟨m,hm,hx⟩ := ht Ω (t ≫ f) (i.hom x)
  refine ⟨m,hm,((AddCommGrpCat.mono_iff_injective i.hom).mp inferInstance) ?_⟩
  rw [map_nsmul,map_zero]
  exact hx

open GeoVolumeTwo
/-- Compare the two factorizations of the projection from the algebraic closure
of K, one through K and one through an algebraic closure of k. -/
lemma sepReduction {k : Type u} [Field k] [IsSepClosed k]
    (p : X ⟶ Spec (.of k)) [IsProper p] (hd : HasDimensionAtMostOne X)
    (K : Type u) [Field K] [IsSepClosed K] [Algebra k K] (F : AbSheaf X) (ht : torsionAb F)
    (iso : ∀ {A B : Scheme.{u}} (i : A ⟶ B) [IsIso i] (M : AbSheaf B), good s i M)
    (pure : ∀ (k L : Type u) [Field k] [Field L] [Algebra k L] [IsPurelyInseparable k L]
      {Y : Scheme.{u}} (q : Y ⟶ Spec (.of k)) [IsProper q] (M : AbSheaf Y),
      good s (pullback.fst q (QC.specMap (k := k) L)) M)
    (alg : ∀ {k : Type u} [Field k] [IsAlgClosed k] {Y : Scheme.{u}}
      (q : Y ⟶ Spec (.of k)) [IsProper q], HasDimensionAtMostOne Y →
      ∀ (L : Type u) [Field L] [IsAlgClosed L] [Algebra k L]
        (M : AbSheaf Y), torsionAb M → good s (pullback.fst q (QC.specMap (k := k) L)) M) :
    good s (pullback.fst p (QC.specMap (k := k) K)) F := by
  let A := AlgebraicClosure k
  let B := AlgebraicClosure K
  letI : Algebra k B := ((algebraMap K B).comp (algebraMap k K)).toAlgebra
  let i : A →ₐ[k] B := IsAlgClosed.lift
  letI : Algebra A B := i.toRingHom.toAlgebra
  let a := QC.specMap (k := k) A
  let b := QC.specMap (k := k) K
  let t := QC.specMap (k := k) B
  have w : t = QC.specMap (k := A) B ≫ a := by
    unfold t a QC.specMap
    rw [← Spec.map_comp]
    congr 1
    ext x
    exact (i.commutes x).symm
  have v : t = QC.specMap (k := K) B ≫ b :=
    Spec.map_comp (CommRingCat.ofHom (algebraMap k K)) (CommRingCat.ofHom (algebraMap K B))
  have hd' : HasDimensionAtMostOne (pullback p a) :=
    (SchemeFoundations.FieldExtensionDimension.dimension_base_change k A p).le.trans hd
  have h₁ := alg (pullback.snd p a) hd' B _ (torsionPull (pullback.fst p a) F ht)
  exact (towerPullback s p b _ t v F iso (pure K B (pullback.snd p b) _)).mp
    ((towerPullback s p a _ t w F iso h₁).mpr (pure k A p F))

/-- Pass from cyclic images to the whole sheaf by filtered colimits. -/
lemma algClosed {k : Type u} [Field k] [IsAlgClosed k]
    (p : X ⟶ Spec (.of k)) [IsProper p] (hd : HasDimensionAtMostOne X)
    (K : Type u) [Field K] [IsAlgClosed K] [Algebra k K] (F : AbSheaf X) (ht : torsionAb F) :
    good s (pullback.fst p (QC.specMap (k := k) K)) F := by
  let t := QC.specMap (k := k) K
  let f := pullback.fst p t
  have hf := EtaSlice.globalComp AddCommGrpCat.{u} c s f
  apply (compares_iff s f hf F).mp
  intro n
  have : AlgebraicGeometry.IsNoetherian X := {
    toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian p
    toCompactSpace := QuasiCompact.compactSpace_of_compactSpace p }
  have : AlgebraicGeometry.IsNoetherian (pullback p t) := {
    toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian (pullback.snd p t)
    toCompactSpace := QuasiCompact.compactSpace_of_compactSpace (pullback.snd p t) }
  have := continuousH ETAA08.groups X n
  have := continuousH ETAA08.groups (pullback p t) n
  have := (s.adj f).isLeftAdjoint
  have := (EtaBasis.abelianStructure X (ULift.{u} ℤ)).1
  obtain ⟨hn,hu,he⟩ := EtaCurveStrata.filteredUnion k X p hd F ht
  refine isoAtUnion.{u} (restrictionNat s f hf n) (cyclicImages F) hn hu he ?_
  rintro _ ⟨A,hA,g,rfl⟩
  obtain ⟨_,_,hc,hb⟩ := EtaCurveStrata.strata k X p hd F A hA g
  exact bounded p K s hf hd _ hc hb n

/-- Restriction on small étale cohomology for proper schemes of dimension at most one. -/
theorem restriction : Specs.GeoVolumeTwo.ETAA02.restriction.{u} := by
  intro k _ _ X p _ hd K _ _ _ F ht n f c s hf
  refine (compares_iff s f hf F).mpr ?_ n
  refine sepReduction s p hd K F ht ?_ ?_ (algClosed s)
  · intro A B i hi M
    have : (direct AddCommGrpCat.{u} c i).IsEquivalence :=
      EtaInseparable.directEquivalence c i (inv i)
        (by rw [IsIso.inv_hom_id]; exact EtaImages.changeId _)
        (by rw [IsIso.hom_inv_id]; exact EtaImages.changeId _)
    exact goodEquiv s i M
  · intro k L _ _ _ _ Y q _ M
    have : AlgebraicGeometry.IsNoetherian Y := {
      toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian q
      toCompactSpace := QuasiCompact.compactSpace_of_compactSpace q }
    have := EtaInseparable.pure_equivalence k L q c
    exact goodEquiv s _ M

end GeoVolumeTwo.ETAA02
