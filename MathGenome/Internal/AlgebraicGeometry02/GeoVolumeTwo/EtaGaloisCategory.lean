import Mathlib.CategoryTheory.Sites.Point.Skyscraper
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaGaloisCategory
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaFiniteCovers
import Mathlib.CategoryTheory.Limits.Constructions.EpiMono

open AlgebraicGeometry CategoryTheory Limits GeoVolumeTwo.Etale GeoVolumeTwo.EtaFiniteCovers
universe u
noncomputable section
namespace GeoVolumeTwo.EtaGaloisCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {X : Scheme.{u}} {Y Z : Cover X}
local instance subcan (S : Scheme.{u}) : S.smallEtaleTopology.Subcanonical :=
  EtaLocSys.subcanonical S

abbrev underlying (X : Scheme.{u}) : Cover X ⥤ Scheme.{u} :=
  (finiteObjects X).ι ⋙ Scheme.Etale.forget X ⋙ Over.forget X

lemma monoLeft (f : Y ⟶ Z) [Mono f] : Mono f.hom.left := by
  have := (EtaLocSys.limits X).1
  have := (EtaLocSys.limits X).2.1
  have hm := ((finiteObjects X).ι ⋙ Scheme.Etale.forget X).map_mono f
  exact (Over.forget X).map_mono (((finiteObjects X).ι ⋙ Scheme.Etale.forget X).map f)

lemma ext {f g : Y ⟶ Z} (h : f.hom.left = g.hom.left) : f = g :=
  (underlying X).map_injective h

def openCover (Y : Cover X) (U : Y.obj.left.Opens) [IsClosedImmersion U.ι] : Cover X :=
  have : IsFinite Y.obj.hom := Y.property
  ⟨Scheme.Etale.mk (U.ι ≫ Y.obj.hom), show IsFinite (U.ι ≫ Y.obj.hom) from inferInstance⟩

def incl (Y : Cover X) (U : Y.obj.left.Opens) [IsClosedImmersion U.ι] : openCover Y U ⟶ Y :=
  ObjectProperty.homMk (MorphismProperty.Over.homMk U.ι rfl)

/-- A finite étale monomorphism is an open immersion with closed image.
Its complementary open gives the other coproduct injection. -/
lemma summand (f : Y ⟶ Z) [Mono f] :
    ∃ (W : Cover X) (g : W ⟶ Z), Nonempty (IsColimit (BinaryCofan.mk f g)) := by
  have := monoLeft f
  have := (maps f f).1
  have := (maps f f).2.1
  have := IsOpenImmersion.of_flat_of_mono f.hom.left
  let U : Z.obj.left.Opens := ⟨(Set.range f.hom.left)ᶜ,
    f.hom.left.isClosedMap.isClosed_range.isOpen_compl⟩
  have : IsClosedImmersion U.ι := .of_isPreimmersion _ (by
    rw [Scheme.Opens.range_ι]; exact f.hom.left.isOpenMap.isOpen_range.isClosed_compl)
  obtain ⟨H⟩ := nonempty_isColimit_binaryCofanMk_of_isCompl f.hom.left U.ι (by
    rw [Scheme.Opens.opensRange_ι]
    constructor
    · rw [disjoint_iff]
      ext x
      exact iff_of_false (fun h => h.2 h.1) (fun h => h)
    · rw [codisjoint_iff]
      ext x
      exact iff_of_true (Classical.em (x ∈ Set.range f.hom.left)) trivial)
  refine ⟨openCover Z U, incl Z U, ⟨?_⟩⟩
  let D (s : BinaryCofan Y (openCover Z U)) :=
    BinaryCofan.mk s.inl.hom.left s.inr.hom.left
  refine BinaryCofan.isColimitMk (fun s => ObjectProperty.homMk
    (MorphismProperty.Over.homMk (H.desc (D s)) ?_)) ?_ ?_ ?_
  · apply BinaryCofan.IsColimit.hom_ext H
    · rw [← Category.assoc, H.fac (D s) ⟨.left⟩]
      exact (MorphismProperty.Over.w s.inl.hom).trans (MorphismProperty.Over.w f.hom).symm
    · rw [← Category.assoc, H.fac (D s) ⟨.right⟩]
      exact MorphismProperty.Over.w s.inr.hom
  · exact fun s => ext (H.fac (D s) ⟨.left⟩)
  · exact fun s => ext (H.fac (D s) ⟨.right⟩)
  · intro s m h k
    apply ext
    apply BinaryCofan.IsColimit.hom_ext H
    · exact (congrArg (fun a => a.hom.left) h).trans (H.fac (D s) ⟨.left⟩).symm
    · exact (congrArg (fun a => a.hom.left) k).trans (H.fac (D s) ⟨.right⟩).symm

lemma noninitial (Y : Cover X) : (IsInitial Y → False) ↔ Nonempty Y.obj.left := by
  constructor
  · intro h
    by_contra! he
    let i : IsInitial Y.obj.left := isInitialOfIsEmpty
    exact h (IsInitial.ofUniqueHom (fun Z => ObjectProperty.homMk
      (MorphismProperty.Over.homMk (i.to _) (i.hom_ext _ _))) fun _ _ => ext (i.hom_ext _ _))
  · rintro ⟨y⟩ i
    have t : (⊥_ Scheme.{u}) := ((i.to (emptyCover X)).hom.left y : (⊥_ Scheme.{u}))
    exact isEmptyElim t

theorem connected : Specs.GeoVolumeTwo.EtaGaloisCategory.connected.{u} := by
  intro X _ _ Y
  constructor
  · intro h
    obtain ⟨y⟩ := (noninitial Y).mp h.notInitial
    obtain ⟨U,_,hc,hU,_⟩ := (components Y).2 y
    have : Mono (incl Y U) := (underlying X).mono_of_mono_map
      (show Mono U.ι from inferInstance)
    have := h.noTrivialComponent _ (incl Y U) ((noninitial _).mpr hU.toNonempty)
    let e : U.toScheme ≅ Y.obj.left := (underlying X).mapIso (asIso (incl Y U))
    exact Function.Surjective.connectedSpace e.hom.homeomorph.surjective e.hom.continuous
  · intro h
    refine ⟨(noninitial _).mpr h.toNonempty, ?_⟩
    intro Z f _ hn
    have := (noninitial Z).mp hn
    have := (maps f f).1
    have := (maps f f).2.1
    have := monoLeft f
    have := onto f.hom.left
    exact (isIso_iff_of_reflects_iso f (underlying X)).mp
      (Flat.isIso_of_surjective_of_mono f.hom.left)

open Opposite Functor TopologicalSpace
/-- On a connected scheme each section of a finite disjoint union of copies
of the base lies in exactly one sheet. -/
lemma constantSections (X : Scheme.{u}) [ConnectedSpace X] (A : Type u) [Finite A] :
    Nonempty (A ≃ ((constantSet X).obj A).obj.obj (op (Scheme.Etale.mk (𝟙 X)))) := by
  obtain ⟨Y,p,hp,he,i,w,c,d⟩ := EtaLocSys.sheets X A
  let V := Scheme.Etale.mk p
  let T := Scheme.Etale.mk (𝟙 X)
  let j : A → (T ⟶ V) := fun a => MorphismProperty.Over.homMk (i a) (w a)
  let e := EtaLocSys.splitConstant (MorphismProperty.Over.mkIdTerminal @Etale X)
    j (Set.eq_univ_of_forall fun y => Set.mem_iUnion.mpr (c y)) d
  suffices h : Function.Bijective j from
    ⟨(Equiv.ofBijective j h).trans (e.inv.hom.app (op T) |> asIso |> Iso.toEquiv)⟩
  let x := Classical.arbitrary X
  constructor
  · intro a b h
    exact d a b x x (congrArg (fun g : T ⟶ V => g.left x) h)
  · intro g
    obtain ⟨a,z,hz⟩ := c (g.left x)
    have := EtaLocSys.sectionOpen p (i a) (w a)
    have := EtaLocSys.sectionClosed p (i a) (w a)
    have : ConnectedSpace T.left := inferInstanceAs (ConnectedSpace X)
    have hc : IsClopen (g.left ⁻¹' Set.range (i a)) :=
      IsClopen.preimage ⟨(i a).isClosedMap.isClosed_range, (i a).isOpenMap.isOpen_range⟩
        g.left.continuous
    have hr : Set.range g.left ⊆ Set.range (i a) := by
      rintro _ ⟨t,rfl⟩
      have ht := hc.eq_univ ⟨x,z,hz⟩
      change t ∈ g.left ⁻¹' Set.range (i a)
      rw [ht]; exact Set.mem_univ _
    refine ⟨a,MorphismProperty.Over.Hom.ext ?_⟩
    have b := EtaLocSys.sectionThrough p (i a) (w a) g.left hr
    rw [← Category.assoc, show g.left ≫ p = 𝟙 X from MorphismProperty.Over.w g] at b
    exact (Category.id_comp (i a)).symm.trans b

/-- Any bijection factors through the adjunction unit, making the unit
injective. Finiteness then gives surjectivity. -/
lemma unitIso {C : Type*} [Category C] {L : Type u ⥤ C} {R : C ⥤ Type u}
    (a : L ⊣ R) (A : Type u) [Finite A] (e : A ≃ R.obj (L.obj A)) :
    IsIso (a.unit.app A) := by
  let m : A ⟶ R.obj (L.obj A) := ↾e
  obtain ⟨f,h⟩ := (a.homEquiv A (L.obj A)).surjective m
  rw [Adjunction.homEquiv_unit] at h
  have hi : Function.Injective (a.unit.app A) := by
    intro x y he
    apply e.injective
    exact show m x = m y by rw [← h]; exact congrArg (R.map f) he
  rw [isIso_iff_bijective]
  refine ⟨hi,?_⟩
  have hs := (Finite.injective_iff_surjective).mp (e.symm.injective.comp hi)
  intro y
  obtain ⟨x,hx⟩ := hs (e.symm y)
  exact ⟨x,e.symm.injective hx⟩

def FinConst (S : Scheme.{u}) (B : SetSheaf S) : Prop :=
  ∃ A : Type u, Finite A ∧ Nonempty ((constantSet S).obj A ≅ B)

/-- The counit identifies the whole diagram with the constant sheaves on
its diagram of sections, so all transition maps are accounted for. -/
lemma constantColimit {S : Scheme.{u}} [ConnectedSpace S]
    {J : Type} [SmallCategory J] [FinCategory J] (K : J ⥤ SetSheaf S)
    (h : ∀ j, FinConst S (K.obj j)) : FinConst S (colimit K) := by
  let T := Scheme.Etale.mk (𝟙 S)
  let R := (sheafSections S.smallEtaleTopology (Type u)).obj (op T)
  let a : constantSet S ⊣ R := constantSheafAdj _ _
    (MorphismProperty.Over.mkIdTerminal @Etale S)
  have hc (j : J) : Finite (R.obj (K.obj j)) ∧ IsIso (a.counit.app (K.obj j)) := by
    obtain ⟨A,hA,⟨e⟩⟩ := h j
    obtain ⟨d⟩ := constantSections S A
    have := unitIso a A d
    refine ⟨Finite.of_equiv A (d.trans (R.mapIso e).toEquiv), ?_⟩
    rw [NatTrans.isIso_app_iff_of_iso _ e.symm]
    exact isIso_of_hom_comp_eq_id _ (a.left_triangle_components A)
  have : ∀ j, Finite ((K ⋙ R).obj j) := fun j => (hc j).1
  have : ∀ j, IsIso ((whiskerLeft K a.counit).app j) := fun j => (hc j).2
  have := NatIso.isIso_of_isIso_app (whiskerLeft K a.counit)
  have : (constantSet S).IsLeftAdjoint := ⟨_,⟨a⟩⟩
  exact ⟨colimit (K ⋙ R), inferInstance, ⟨preservesColimitIso (constantSet S) (K ⋙ R) ≪≫
    HasColimit.isoOfNatIso (F := (K ⋙ R) ⋙ constantSet S) (G := K)
      (asIso (whiskerLeft K a.counit))⟩⟩

lemma finiteComponents (A : Type u) [TopologicalSpace A] [NoetherianSpace A] :
    Finite (ConnectedComponents A) := by
  have : Finite ↥(irreducibleComponents A) := NoetherianSpace.finite_irreducibleComponents.to_subtype
  choose x hx using (ConnectedComponents.surjective_coe (α := A))
  apply Finite.of_injective (fun b : ConnectedComponents A =>
    (⟨irreducibleComponent (x b),irreducibleComponent_mem_irreducibleComponents _⟩ :
      ↥(irreducibleComponents A)))
  intro b c e
  have he : irreducibleComponent (x b) = irreducibleComponent (x c) := congrArg Subtype.val e
  have h : x b ∈ connectedComponent (x c) :=
    isIrreducible_irreducibleComponent.2.isPreconnected.subset_connectedComponent
      mem_irreducibleComponent (he ▸ mem_irreducibleComponent)
  rw [← connectedComponents_preimage_singleton] at h
  exact (hx b).symm.trans ((show ConnectedComponents.mk (x b) = ConnectedComponents.mk (x c)
    from h).trans (hx c))

lemma refineConnected [IsLocallyNoetherian X] (V : X.Etale) (v : V.left) :
    ∃ (U : X.Etale) (u : U.left), U.hom u = V.hom v ∧ ConnectedSpace U.left ∧
      Nonempty (U ⟶ V) := by
  have := LocallyOfFiniteType.isLocallyNoetherian (Y := X) (X := V.left) V.hom
  obtain ⟨i,y,hy⟩ := V.left.affineCover.exists_eq v
  let S := V.left.affineCover.X i
  let f : S ⟶ V.left := V.left.affineCover.f i
  have : IsLocallyNoetherian S := inferInstanceAs (IsLocallyNoetherian (V.left.affineCover.X i))
  have : AlgebraicGeometry.IsNoetherian S := { toIsLocallyNoetherian := this }
  have := finiteComponents S
  let W : S.Opens := ⟨connectedComponent y, componentOpen y⟩
  let U := Scheme.Etale.mk (W.ι ≫ f ≫ V.hom)
  refine ⟨U,⟨y,mem_connectedComponent⟩, ?_, ?_,
    ⟨MorphismProperty.Over.homMk (W.ι ≫ f) (Category.assoc ..)⟩⟩
  · exact congrArg V.hom hy
  · exact isConnected_iff_connectedSpace.mp isConnected_connectedComponent

/-- Take a common refinement at a geometric point and pass to a connected
component of an affine neighbourhood. -/
lemma common [IsLocallyNoetherian X] {J : Type} [Fintype J] (V : J → X.Etale)
    (x : X) (h : ∀ j, ∃ y, (V j).hom y = x) :
    ∃ (U : X.Etale) (u : U.left), U.hom u = x ∧ ConnectedSpace U.left ∧
      ∀ j, Nonempty (U ⟶ V j) := by
  classical
  let Ω := SeparableClosure (X.residueField x)
  let s : Point X Ω := (Scheme.SpecToEquivOfField Ω X).symm
    ⟨x, CommRingCat.ofHom (algebraMap (X.residueField x) Ω)⟩
  have hs : s default = x := by simp [s]
  let H := Scheme.Etale.forget X ⋙ coyoneda.obj (op (Over.mk s))
  choose y hy using h
  choose t ht _ using fun j => Scheme.exists_fac_of_etale_of_isSepClosed
    (V j).hom s (y j) ((hy j).trans hs.symm)
  let d : J → H.Elements := fun j => H.elementsMk (V j) (Over.homMk (t j) (ht j))
  obtain ⟨k,f,_⟩ := IsCofiltered.inf_exists (Finset.univ.image d) ∅
  obtain ⟨U,u,hu,hc,⟨g⟩⟩ := refineConnected k.obj (k.val.left (default : Spec (.of Ω)))
  refine ⟨U,u,hu.trans ?_,hc, fun j => ⟨g ≫
    (f (Finset.mem_image_of_mem d (Finset.mem_univ j))).1⟩⟩
  exact (congrArg (fun a : Point X Ω => a default) (show k.val.left ≫ k.obj.hom = s from Over.w k.val)).trans hs

abbrev res (U : X.Etale) := restrict (Type u) EtaImages.continuity.2 U.hom

def resConstant (U : X.Etale) (A : Type u) :
    (res U).obj ((constantSet X).obj A) ≅ (constantSet U.left).obj A :=
  ((EtaImages.sets.2.2 U.hom).1 EtaImages.continuity.2).some.symm.app _ ≪≫
    (EtaLocSys.constantChange U.hom).app A

/-- Restrict along the common neighbourhood, compute the colimit there,
and return to the slice description of local constancy. -/
lemma locallyConstantColimit [IsLocallyNoetherian X] {J : Type} [SmallCategory J]
    [FinCategory J] (K : J ⥤ SetSheaf X) (h : ∀ j, finiteLocallyConstantSet (K.obj j)) :
    finiteLocallyConstantSet (colimit K) := by
  intro x
  choose V y hy A hA e using fun j => h j x
  obtain ⟨U,u,hu,hc,f⟩ := common V x (fun j => ⟨y j,hy j⟩)
  have hs (j : J) : FinConst U.left ((K ⋙ res U).obj j) := by
    let D := EtaLocSys.toSlice U ⋙ Over.map (f j).some
    let i : (res U).obj (K.obj j) ≅ (res U).obj ((constantSet X).obj (A j)) :=
      (sheafToPresheaf _ _).preimageIso (isoWhiskerLeft D.op (e j).some)
    exact ⟨A j,hA j,⟨(i ≪≫ resConstant U (A j)).symm⟩⟩
  obtain ⟨B,hB,⟨b⟩⟩ := constantColimit (S := U.left) (K ⋙ res U) hs
  have := (EtaImages.sets.2.1 U.hom).2.1
  have : PreservesColimit K (res U) :=
    preservesColimit_of_natIso K ((EtaImages.sets.2.2 U.hom).1 EtaImages.continuity.2).some
  let a := preservesColimitIso (res U) K ≪≫ b.symm ≪≫ (resConstant U B).symm
  let k := NatIso.op (EtaLocSys.sliceComparison U)
  exact ⟨U,u,hu,B,hB,⟨isoWhiskerRight k (colimit K).obj ≪≫
    isoWhiskerLeft (EtaLocSys.fromSlice U).op ((sheafToPresheaf _ _).mapIso a) ≪≫
    isoWhiskerRight k.symm ((constantSet X).obj B).obj⟩⟩

abbrev rep (X : Scheme.{u}) := (finiteObjects X).ι ⋙ X.smallEtaleTopology.yoneda

local instance creates [IsLocallyNoetherian X] {J : Type} [SmallCategory J] [FinCategory J] :
    CreatesColimitsOfShape J (rep X) where
  CreatesColimit {K} := by
    have h : finiteLocallyConstantSet (colimit (K ⋙ rep X)) := by
      apply locallyConstantColimit
      intro j
      exact (EtaLocSys.classification X _).mpr ⟨K.obj j,⟨Iso.refl _⟩⟩
    let Y := ((EtaLocSys.classification X _).mp h).choose
    exact createsColimitOfFullyFaithfulOfIso Y
      ((EtaLocSys.classification X _).mp h).choose_spec.some

local instance colims [IsLocallyNoetherian X] : HasFiniteColimits (Cover X) where
  out _J _ _ := ⟨fun K => hasColimit_of_created K (rep X)⟩

lemma preserves [IsLocallyNoetherian X] : PreservesFiniteColimits (rep X) where
  preservesFiniteColimits _J _ _ :=
    preservesColimitOfShape_of_createsColimitsOfShape_and_hasColimitsOfShape _

theorem preGalois : Specs.GeoVolumeTwo.EtaGaloisCategory.preGalois.{u} := by
  intro X _ _
  have := (EtaLocSys.limits X).1
  refine { monoInducesIsoOnDirectSummand := summand, hasQuotientsByFiniteGroups := ?_ }
  intro G _ _
  obtain ⟨G₀,_,_,⟨e⟩⟩ := Finite.exists_type_univ_nonempty_mulEquiv.{u,0} G
  exact hasColimitsOfShape_of_equivalence e.toSingleObjEquiv.symm

theorem geometricFiber : Specs.GeoVolumeTwo.EtaGaloisCategory.geometricFiber.{u} := by
  intro X _ _ Ω _ _ s h
  have p := preGalois X
  have := (EtaLocSys.limits X).2.2
  have := preserves (X := X)
  let e : rep X ⋙ stalkSet s ≅ EtaFiniteCovers.fiber s h ⋙ FintypeCat.incl :=
    isoWhiskerLeft (finiteObjects X).ι (EtaLocSys.fibres X Ω s).some
  have := preservesFiniteLimits_of_natIso e
  have := preservesFiniteColimits_of_natIso e
  have := preservesFiniteLimits_of_reflects_of_preserves (EtaFiniteCovers.fiber s h) FintypeCat.incl
  have := preservesFiniteColimits_of_reflects_of_preserves (EtaFiniteCovers.fiber s h) FintypeCat.incl
  refine ⟨p,{ reflectsIsos := reflects s h, preservesQuotientsByFiniteGroups := ?_ }⟩
  intro G _ _
  obtain ⟨G₀,_,_,⟨e⟩⟩ := Finite.exists_type_univ_nonempty_mulEquiv.{u,0} G
  exact preservesColimitsOfShape_of_equiv e.toSingleObjEquiv.symm _

theorem epi : Specs.GeoVolumeTwo.EtaGaloisCategory.epi.{u} := by
  intro X _ _ Ω _ _ s Y Z f
  obtain ⟨p,hf⟩ := geometricFiber s (EtaFiniteCovers.finite s)
  constructor
  · intro _
    exact PreGaloisCategory.surjective_on_fiber_of_epi (EtaFiniteCovers.fiber s (EtaFiniteCovers.finite s)) f
  · intro hs
    exact (EtaFiniteCovers.fiber s (EtaFiniteCovers.finite s)).epi_of_epi_map
      (ConcreteCategory.epi_of_surjective _ hs)

end GeoVolumeTwo.EtaGaloisCategory
