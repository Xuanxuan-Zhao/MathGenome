import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MOD07Diagram

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u
noncomputable section
namespace GeoVolumeTwo.MOD07Descent
open Deformations
set_option backward.isDefEq.respectTransparency false

theorem reductionHomeomorph : Specs.GeoVolumeTwo.MOD07Diagram.reductionHomeomorph.{u} := by
  intro k _ A B e Z Y r b a h
  have hi : IsClosedImmersion (inclusion e) := IsClosedImmersion.spec_of_surjective _ e.onto
  have hs : Surjective (inclusion e) := by
    constructor
    intro x
    have := Ring.KrullDimLE.subsingleton_primeSpectrum A.ring
    exact ⟨(⟨IsLocalRing.maximalIdeal B.ring, inferInstance⟩ : PrimeSpectrum B.ring),
      @Subsingleton.elim (PrimeSpectrum A.ring) _ _ _⟩
  have : IsClosedImmersion r := MorphismProperty.of_isPullback (P := @IsClosedImmersion) h.flip hi
  have : Surjective r := MorphismProperty.of_isPullback (P := @Surjective) h.flip hs
  exact isHomeomorph_iff_isEmbedding_surjective.mpr ⟨r.isEmbedding,r.surjective⟩

variable {I : Type u} [Preorder I] {F : I ⥤ Scheme.{u}}

private def Refines (t : Cocone F) : Prop :=
  ∀ {i j : I} (x : F.obj i) (y : F.obj j), t.ι.app i x = t.ι.app j y →
    ∃ (l : I) (f : l ⟶ i) (g : l ⟶ j) (z : F.obj l), F.map f z = x ∧ F.map g z = y

private lemma directed (t : Cocone F) (h : Refines t) :
    (F ⋙ Scheme.forget).IsLocallyDirected := by
  constructor
  intro i j k f g x y he
  apply h (i := i) (j := j) x y
  change F.map f x = F.map g y at he
  rw [← t.w f, ← t.w g, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, he]
  rfl

open Scheme.IsLocallyDirected

/-- The comparison from the glued scheme is bijective by refinement and
coverage. On each chart it is open and induces isomorphisms on stalks. -/
private lemma openColimit (t : Cocone F) (ho : ∀ i, IsOpenImmersion (t.ι.app i))
    (hs : ∀ x : t.pt, ∃ i, ∃ y : F.obj i, t.ι.app i y = x)
    (hr : Refines t) : Nonempty (IsColimit t) := by
  have maps : ∀ {i j} (f : i ⟶ j), IsOpenImmersion (F.map f) := by
    intro i j f
    have : IsOpenImmersion (F.map f ≫ t.ι.app j) := by rw [t.w]; exact ho i
    exact IsOpenImmersion.of_comp _ (t.ι.app j)
  have := directed t hr
  let d := colimit.desc F t
  have fac (i) : colimit.ι F i ≫ d = t.ι.app i := colimit.ι_desc t i
  have ev (i) (x : F.obj i) : d (colimit.ι F i x) = t.ι.app i x := by
    rw [← Scheme.Hom.comp_apply, fac]
    rfl
  have hi : Function.Injective d := by
    intro x y h
    obtain ⟨i, a, rfl⟩ := ι_jointly_surjective F x
    obtain ⟨j, b, rfl⟩ := ι_jointly_surjective F y
    rw [ev, ev] at h
    exact (ι_eq_ι_iff F).mpr (hr a b h)
  have sur : Function.Surjective d := by
    intro x
    obtain ⟨i,y,rfl⟩ := hs x
    exact ⟨_, ev i y⟩
  have op : IsOpenMap d := by
    intro U hU
    apply isOpen_iff_forall_mem_open.mpr
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨i,a,rfl⟩ := ι_jointly_surjective F x
    refine ⟨t.ι.app i '' (colimit.ι F i ⁻¹' U), ?_,
      (t.ι.app i).isOpenEmbedding.isOpenMap _ (hU.preimage (colimit.ι F i).continuous),
      a, hx, (ev i a).symm⟩
    rintro _ ⟨b,hb,rfl⟩
    exact ⟨_,hb,ev i b⟩
  have : IsIso d := by
    refine (isIso_iff_isIso_stalkMap d).mpr
      ⟨(TopCat.isIso_iff_isHomeomorph _).mpr ⟨d.continuous, op, hi, sur⟩, ?_⟩
    intro x
    obtain ⟨i,a,rfl⟩ := ι_jointly_surjective F x
    have : IsOpenImmersion (colimit.ι F i ≫ d) := by rw [fac]; exact ho i
    have : IsIso (d.stalkMap (colimit.ι F i a) ≫ (colimit.ι F i).stalkMap a) := by
      rw [← Scheme.Hom.stalkMap_comp]
      infer_instance
    exact IsIso.of_isIso_comp_right _ ((colimit.ι F i).stalkMap a)
  exact ⟨IsColimit.ofIsoColimit (colimit.isColimit F) (Cocone.ext (asIso d) (fun i => fac i))⟩

theorem coverColimit : Specs.GeoVolumeTwo.MOD07Diagram.coverColimit.{u} := by
  intro I _ k _ B X _ _ D C
  exact openColimit _ C.immersions C.covers C.refine

variable {k : Type u} [Field k] {A B : ArtinBase k} {X : SchemeOverRing k}
  [Smooth X.hom] [IsProper X.hom] {D : Deformation X B}
  {e : SmallExtension A B} {C : CoverDiagram D I}

lemma LocalDiagram.homeomorph (P : LocalDiagram e C) (i : I) :
    IsHomeomorph (P.r.app i).base :=
  reductionHomeomorph e _ _ _ (P.cartesian i)

private lemma naturalPoint (P : LocalDiagram e C) {i j : I} (f : i ⟶ j) (x : C.Z.obj i) :
    P.Y.map f (P.r.app i x) = P.r.app j (C.Z.map f x) := by
  rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, P.r.naturality]

private lemma liftRefinement (P : LocalDiagram e C) {i j : I}
    (x : C.Z.obj i) (y : C.Z.obj j) (h : C.j.app i x = C.j.app j y) :
    ∃ (l : I) (f : l ⟶ i) (g : l ⟶ j) (z : P.Y.obj l),
      P.Y.map f z = P.r.app i x ∧ P.Y.map g z = P.r.app j y := by
  obtain ⟨l,f,g,z,rfl,rfl⟩ := C.refine x y h
  exact ⟨l,f,g,P.r.app l z,naturalPoint P f z,naturalPoint P g z⟩

lemma LocalDiagram.directed (P : LocalDiagram e C) :
    (P.Y ⋙ Scheme.forget).IsLocallyDirected := by
  constructor
  intro i j m f g x y h
  change P.Y.map f x = P.Y.map g y at h
  obtain ⟨a,rfl⟩ := (P.homeomorph i).surjective x
  obtain ⟨b,rfl⟩ := (P.homeomorph j).surjective y
  change P.Y.map f (P.r.app i a) = P.Y.map g (P.r.app j b) at h
  rw [naturalPoint, naturalPoint] at h
  have eq : C.Z.map f a = C.Z.map g b := (P.homeomorph m).injective h
  apply liftRefinement P a b
  let t := Cocone.mk D.space.left C.j
  change t.ι.app i a = t.ι.app j b
  rw [← t.w f, ← t.w g, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, eq]
  rfl

theorem localColimit : Specs.GeoVolumeTwo.MOD07Diagram.localColimit.{u} := by
  intro I _ k _ A B X _ _ D e C P
  have := P.directed
  have maps : ∀ {i j} (f : i ⟶ j), IsOpenImmersion (P.Y.map f) := P.immersions
  exact ⟨colimit.cocone P.Y, fun i => inferInstanceAs (IsOpenImmersion (colimit.ι P.Y i)),
    ι_jointly_surjective P.Y, ⟨colimit.isColimit P.Y⟩⟩

theorem compatibleColimit : Specs.GeoVolumeTwo.MOD07Diagram.compatibleColimit.{u} := by
  intro I _ k _ A B X _ _ D e C P t ho hs h hh w
  apply openColimit t ho hs
  intro i j x y he
  obtain ⟨a,rfl⟩ := (P.homeomorph i).surjective x
  obtain ⟨b,rfl⟩ := (P.homeomorph j).surjective y
  apply liftRefinement P a b
  apply hh.injective
  change t.ι.app i (P.r.app i a) = t.ι.app j (P.r.app j b) at he
  rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, w, w] at he
  exact he

theorem realizationColimit : Specs.GeoVolumeTwo.MOD07Diagram.realizationColimit.{u} := by
  intro I _ k _ A B X _ _ D e C P L R
  let h := L.reduction.inv.left ≫ projection L.family.space (inclusion e)
  refine compatibleColimit P _ R.immersions R.covers h ?_ R.marked
  apply reductionHomeomorph e h D.space.hom L.family.space.hom
  have snd : L.reduction.inv.left ≫ pullback.snd L.family.space.hom (inclusion e) =
      D.space.hom := Over.w L.reduction.inv
  have w : h ≫ L.family.space.hom = D.space.hom ≫ inclusion e := by
    unfold h projection
    rw [Category.assoc, pullback.condition, ← Category.assoc, snd]
  exact IsPullback.of_iso_pullback ⟨w⟩ (asIso L.reduction.inv.left) rfl snd

end GeoVolumeTwo.MOD07Descent
