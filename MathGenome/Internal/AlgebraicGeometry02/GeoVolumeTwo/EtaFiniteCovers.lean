import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaFiniteCovers
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaLocSys
import Mathlib.Topology.Connected.CardComponents
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono

open AlgebraicGeometry CategoryTheory Limits GeoVolumeTwo.Etale
universe u
noncomputable section
namespace GeoVolumeTwo.EtaFiniteCovers
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {X Y Z : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]

theorem finite : Specs.GeoVolumeTwo.EtaFiniteCovers.finite.{u} := by
  intro X Ω _ _ s Y
  have := EtaLocSys.finiteLifts Y.obj Y.property s
  apply Finite.of_injective (fun a : (lifts s).obj Y =>
    (⟨a.left, Over.w a⟩ : Lifts Y.obj.hom s))
  exact fun a b e => Over.OverMorphism.ext (congrArg Subtype.val e)

/-- The geometric fibre functor with its finiteness proof supplied. -/
abbrev F (s : Point X Ω) : Cover X ⥤ FintypeCat.{u} := fiber s (finite s)

/-- The empty scheme gives a cover even when the base is nonempty. -/
def emptyCover (X : Scheme.{u}) : Cover X :=
  ⟨MorphismProperty.Over.mk ⊤ (initial.to X) (by infer_instance),
    show IsFinite (initial.to X) from inferInstance⟩

lemma eqSquare (f g : Y ⟶ Z) (p : Z ⟶ X) (w : f ≫ p = g ≫ p) :
    IsPullback (equalizer.ι f g) (equalizer.ι f g ≫ f)
      (pullback.lift f g w) (pullback.diagonal p) := by
  refine ⟨⟨by ext <;> simp [equalizer.condition f g]⟩,
    ⟨PullbackCone.IsLimit.mk _ ?_ ?_ ?_ ?_⟩⟩
  · refine fun s => equalizer.lift s.fst ?_
    have a : s.fst ≫ f = s.snd := by simpa using congr($s.condition ≫ pullback.fst p p)
    have b : s.fst ≫ g = s.snd := by simpa using congr($s.condition ≫ pullback.snd p p)
    exact a.trans b.symm
  · exact fun s => by simp
  · exact fun s => by simpa using congr($s.condition ≫ pullback.fst p p)
  · exact fun s m hm _ => by ext; simp [*]

theorem maps : Specs.GeoVolumeTwo.EtaFiniteCovers.maps.{u} := by
  intro X Y Z f g
  have : IsFinite Z.obj.hom := Z.property
  have : IsFinite (f.hom.left ≫ Z.obj.hom) := by
    rw [MorphismProperty.Over.w]; exact Y.property
  have sq := eqSquare f.hom.left g.hom.left Z.obj.hom
    ((MorphismProperty.Over.w f.hom).trans (MorphismProperty.Over.w g.hom).symm)
  exact ⟨IsFinite.of_comp _ Z.obj.hom, inferInstance,
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) sq.flip (by infer_instance),
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) sq.flip (by infer_instance)⟩

lemma componentOpen {A : Type u} [TopologicalSpace A] [Finite (ConnectedComponents A)]
    (a : A) : IsOpen (connectedComponent a) := by
  have hc (b : ConnectedComponents A) : IsClosed (ConnectedComponents.mk ⁻¹' {b}) := by
    obtain ⟨x,rfl⟩ := ConnectedComponents.surjective_coe b
    rw [connectedComponents_preimage_singleton]
    exact isClosed_connectedComponent
  rw [← connectedComponents_preimage_singleton, ← isClosed_compl_iff, ← Set.preimage_compl]
  rw [← Set.biUnion_of_singleton ({ConnectedComponents.mk a}ᶜ), Set.preimage_iUnion₂]
  exact (Set.toFinite _).isClosed_biUnion fun b _ => hc b

lemma onto [ConnectedSpace X] [Nonempty Y] (p : Y ⟶ X) [Etale p] [IsFinite p] :
    Surjective p := by
  have h : IsClopen (Set.range p) := ⟨p.isClosedMap.isClosed_range, p.isOpenMap.isOpen_range⟩
  exact ⟨Set.range_eq_univ.mp (h.eq_univ (Set.range_nonempty _))⟩

theorem components : Specs.GeoVolumeTwo.EtaFiniteCovers.components.{u} := by
  intro X _ _ Y
  have : IsFinite Y.obj.hom := Y.property
  let p : Y.obj.left ⟶ X := Y.obj.hom
  have fin : Finite (ConnectedComponents Y.obj.left) :=
    p.isOpenMap.finite_connectedComponents_of_finite_preimage_singleton_of_connectedSpace
      p.isClosedMap (p.finite_preimage_singleton (Classical.arbitrary X))
  refine ⟨fin, fun y => ?_⟩
  let U : Y.obj.left.Opens := ⟨connectedComponent y, componentOpen y⟩
  have hc : IsClosedImmersion U.ι := .of_isPreimmersion _ (by
    rw [Scheme.Opens.range_ι]; exact isClosed_connectedComponent)
  have h : ConnectedSpace U := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  exact ⟨U, rfl, hc, h, inferInstance, inferInstance, onto (X := X) (Y := U) _⟩

/-- A missing clopen subset would map onto the connected base and would
therefore contain a lift of the chosen point. -/
lemma surjectiveOfLifts [ConnectedSpace X] (s : Point X Ω) (p : Y ⟶ X)
    [Etale p] [IsFinite p] (f : Z ⟶ Y) [Etale f] [IsFinite f]
    (h : ∀ t : Point Y Ω, t ≫ p = s → ∃ a, a ≫ f = t) : Surjective f := by
  let S := (Set.range f)ᶜ
  have hc : IsClopen S := IsClopen.compl ⟨f.isClosedMap.isClosed_range, f.isOpenMap.isOpen_range⟩
  constructor
  intro y
  by_contra n
  have hi : IsClopen (p '' S) := ⟨p.isClosedMap _ hc.1, p.isOpenMap _ hc.2⟩
  have e := hi.eq_univ ⟨p y, y, n, rfl⟩
  obtain ⟨b,hb,he⟩ : s default ∈ p '' S := e.symm ▸ Set.mem_univ _
  obtain ⟨t,ht,ht'⟩ := Scheme.exists_fac_of_etale_of_isSepClosed p s b he
  obtain ⟨a,rfl⟩ := h t ht
  exact hb ⟨a default, ht'⟩

/-- Apply the surjectivity test twice, to the map and to its diagonal. -/
lemma isoOfLifts [ConnectedSpace X] (s : Point X Ω) (p : Y ⟶ X)
    [Etale p] [IsFinite p] (f : Z ⟶ Y) [Etale f] [IsFinite f]
    (hs : ∀ t : Point Y Ω, t ≫ p = s → ∃ a, a ≫ f = t)
    (hi : ∀ a b : Point Z Ω, a ≫ f ≫ p = s → a ≫ f = b ≫ f → a = b) : IsIso f := by
  have := surjectiveOfLifts s p f hs
  have : Surjective (pullback.diagonal f) := by
    apply surjectiveOfLifts s (pullback.fst f f ≫ f ≫ p)
    intro t ht
    have e := hi (t ≫ pullback.fst f f) (t ≫ pullback.snd f f)
      (by rwa [Category.assoc]) (by simp [pullback.condition])
    exact ⟨t ≫ pullback.fst f f, by ext <;> simp [e]⟩
  have : Mono f := (pullback.isIso_diagonal_iff f).mp (Flat.isIso_of_surjective_of_mono _)
  exact Flat.isIso_of_surjective_of_mono f

theorem reflects : Specs.GeoVolumeTwo.EtaFiniteCovers.reflects.{u} := by
  intro X _ _ Ω _ _ s h
  constructor
  intro A B f hf
  have bij := ConcreteCategory.bijective_of_isIso ((fiber s h).map f)
  have : IsFinite B.obj.hom := B.property
  have := (maps f f).1
  apply (isIso_iff_of_reflects_iso f
    ((finiteObjects X).ι ⋙ Scheme.Etale.forget X ⋙ Over.forget X)).mp
  apply isoOfLifts (X := X) (Y := B.obj.left) (Z := A.obj.left) s B.obj.hom f.hom.left
  · intro t ht
    obtain ⟨a,ha⟩ := bij.2 (Over.homMk t ht)
    exact ⟨a.left, congrArg (fun b : (lifts s).obj B => b.left) ha⟩
  · intro a b ha e
    have hb : b ≫ f.hom.left ≫ B.obj.hom = s := by
      rw [← Category.assoc, ← e, Category.assoc, ha]
    rw [MorphismProperty.Over.w] at ha hb
    have eq : (Over.homMk a ha : (lifts s).obj A) = Over.homMk b hb := by
      apply bij.1
      apply Over.OverMorphism.ext
      exact e
    exact congrArg (fun b : (lifts s).obj A => b.left) eq

open TopologicalSpace

lemma finiteClopens (A : Type u) [TopologicalSpace A] [NoetherianSpace A] :
    Finite {S : Set A // IsClopen S} := by
  have : Finite ↥(irreducibleComponents A) := NoetherianSpace.finite_irreducibleComponents.to_subtype
  let code (S : {S : Set A // IsClopen S}) : Set ↥(irreducibleComponents A) :=
    {C | C.val ⊆ S.val}
  have mem (S : {S : Set A // IsClopen S}) (x : A) :
      x ∈ S.val ↔ (⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x⟩ :
        ↥(irreducibleComponents A)) ∈ code S := by
    refine ⟨fun h => ?_, fun h => h mem_irreducibleComponent⟩
    exact (isIrreducible_irreducibleComponent.2.isPreconnected.subset_connectedComponent
      mem_irreducibleComponent).trans (S.property.connectedComponent_subset h)
  apply Finite.of_injective code
  intro S T e
  exact Subtype.ext (Set.ext fun x => by rw [mem, mem T, e])

/-- A section is determined by its clopen image. -/
lemma finiteSections (p : Y ⟶ X) [Etale p] [IsFinite p] [AlgebraicGeometry.IsNoetherian X] :
    Finite {i : X ⟶ Y // i ≫ p = 𝟙 X} := by
  have : AlgebraicGeometry.IsNoetherian Y :=
    @AlgebraicGeometry.IsNoetherian.mk Y (LocallyOfFiniteType.isLocallyNoetherian p)
      (QuasiCompact.compactSpace_of_compactSpace p)
  have := finiteClopens Y
  let code (i : {i : X ⟶ Y // i ≫ p = 𝟙 X}) : {S : Set Y // IsClopen S} :=
    ⟨Set.range i.val, by
      have := EtaLocSys.sectionOpen p i.val i.property
      have := EtaLocSys.sectionClosed p i.val i.property
      exact ⟨i.val.isClosedEmbedding.isClosed_range, i.val.isOpenEmbedding.isOpen_range⟩⟩
  apply Finite.of_injective code
  intro i j e
  have h := EtaLocSys.sectionThrough p j.val j.property i.val
    (congrArg Subtype.val e).le
  rw [← Category.assoc, i.property, Category.id_comp] at h
  exact Subtype.ext h.symm

lemma finiteHom [IsLocallyNoetherian X] (A : X.Etale) [CompactSpace A.left] (B : Cover X) :
    Finite (A ⟶ B.obj) := by
  have : AlgebraicGeometry.IsNoetherian A.left :=
    @AlgebraicGeometry.IsNoetherian.mk A.left
      (LocallyOfFiniteType.isLocallyNoetherian (show A.left ⟶ X from A.hom)) inferInstance
  have : IsFinite B.obj.hom := B.property
  let p : pullback B.obj.hom A.hom ⟶ A.left := pullback.snd _ _
  have hp : IsFinite p := by unfold p; infer_instance
  have he : Etale p := by unfold p; infer_instance
  have := finiteSections p
  let i (f : A ⟶ B.obj) : {j : A.left ⟶ pullback B.obj.hom A.hom // j ≫ p = 𝟙 _} :=
    ⟨pullback.lift f.left (𝟙 _) (by rw [MorphismProperty.Over.w,Category.id_comp]),
      pullback.lift_snd ..⟩
  apply Finite.of_injective i
  intro f g e
  apply MorphismProperty.Over.Hom.ext
  simpa [i] using congrArg (fun j => j.val ≫ pullback.fst B.obj.hom A.hom) e

open Functor

def restrictFinite {C D : Type (u+1)} [Category.{u} C] [Category.{u} D]
    (G : C ⥤ D ⥤ Type u) (h : ∀ c d, Finite ((G.obj c).obj d)) :
    C ⥤ D ⥤ FintypeCat.{u} where
  obj c := ObjectProperty.lift (fun T : Type u => Finite T) (G.obj c) (h c)
  map f := {
    app d := FintypeCat.homMk ((G.map f).app d)
    naturality := fun _ _ g => by
      apply FintypeCat.incl.map_injective
      exact (G.map f).naturality g }
  map_id c := by
    ext1
    funext d
    apply FintypeCat.incl.map_injective
    exact NatTrans.congr_app (G.map_id c) d
  map_comp f g := by
    ext1
    funext d
    apply FintypeCat.incl.map_injective
    exact NatTrans.congr_app (G.map_comp f g) d

lemma smallOfFinite {C D : Type (u+1)} [Category.{u} C] [Category.{u} D]
    [EssentiallySmall.{u} D] (G : C ⥤ D ⥤ Type u) [G.Full] [G.Faithful]
    (h : ∀ c d, Finite ((G.obj c).obj d)) : EssentiallySmall.{u} C := by
  let F := restrictFinite G h
  let I := (whiskeringRight D FintypeCat.{u} (Type u)).obj FintypeCat.incl
  have : (F ⋙ I).Full := inferInstanceAs G.Full
  have : (F ⋙ I).Faithful := inferInstanceAs G.Faithful
  have : F.Full := Full.of_comp_faithful F I
  have : F.Faithful := Faithful.of_comp F I
  let e : (D ⥤ FintypeCat.{u}) ≌ (SmallModel.{u} D ⥤ FintypeCat.Skeleton) :=
    (equivSmallModel D).congrLeft.trans FintypeCat.Skeleton.equivalence.symm.congrRight
  exact essentiallySmall_of_fully_faithful (F ⋙ e.functor)

/-- Restrict representables to the affine étale site. Their values are finite
by the section argument, and restriction is fully faithful by site comparison. -/
theorem small : Specs.GeoVolumeTwo.EtaFiniteCovers.small.{u} := by
  intro X _ _
  have := EtaLocSys.subcanonical X
  let G := (finiteObjects X).ι ⋙ X.smallEtaleTopology.yoneda ⋙
    (Scheme.AffineEtale.sheafEquiv X (Type u)).inverse ⋙
    sheafToPresheaf (Scheme.AffineEtale.topology X) (Type u)
  apply smallOfFinite G
  intro B A
  have : CompactSpace ((Scheme.AffineEtale.Spec X).obj A.unop).left := by
    rw [Scheme.AffineEtale.Spec_obj_left]
    infer_instance
  exact finiteHom ((Scheme.AffineEtale.Spec X).obj A.unop) B
end GeoVolumeTwo.EtaFiniteCovers
