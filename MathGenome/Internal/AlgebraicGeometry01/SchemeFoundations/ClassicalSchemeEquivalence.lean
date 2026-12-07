import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ClassicalSchemeEquivalence
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ClassicalPrevarieties
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AffineClosedPointComparison
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FiniteTypeClosedPoints
import Batteries.Tactic.OpenPrivate
import Mathlib.Topology.Order.Category.FrameAdjunction
import Mathlib.Topology.Sheaves.Functors
import Mathlib.Topology.Sheaves.Forget

import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ClassicalComparisonMorphisms
/-! The closed-point equivalence, with the inverse constructed by adjoining generic points. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Topology
open Specs.SchemeFoundations.ClassicalComparisonMorphisms
open Specs.SchemeFoundations.ClassicalPrevarieties
open Specs.SchemeFoundations.FiniteTypeClosedPoints
open Specs.SchemeFoundations.FiniteTypeMorphisms
open Specs.SchemeFoundations.AffineClosedPointComparison
open Specs.SchemeFoundations.ClassicalAffineSets

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace SchemeFoundations.ClassicalSchemeEquivalence

universe u

variable {k : Type u} [Field k] [IsAlgClosed k]

open private iso_isLocal forgetPreservesLimits from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ClassicalPrevarieties

/-- A presheafed-space isomorphism of classical prevarieties is a regular isomorphism. -/
private def regularIsoOfPresheafedIso {P Q : Prevariety k}
    (e : P.space.toPresheafedSpace ≅ Q.space.toPresheafedSpace) : P ≅ Q := by
  let h : LocalMorphism P Q := ⟨e.hom, fun x => iso_isLocal (PresheafedSpace.stalkMap.stalkIso e x)⟩
  let i : LocalMorphism Q P := ⟨e.inv, fun x => iso_isLocal (PresheafedSpace.stalkMap.stalkIso e.symm x)⟩
  let e₁ := (ClassicalPrevarieties.regular_map_equivalence P Q).choose
  let e₂ := (ClassicalPrevarieties.regular_map_equivalence Q P).choose
  have hh : (e₁.symm h).val = e.hom.base := by
    rw [← (ClassicalPrevarieties.regular_map_equivalence P Q).choose_spec (e₁.symm h)]
    change (e₁ (e₁.symm h)).val.base = e.hom.base
    rw [e₁.apply_symm_apply]
  have hi : (e₂.symm i).val = e.inv.base := by
    rw [← (ClassicalPrevarieties.regular_map_equivalence Q P).choose_spec (e₂.symm i)]
    change (e₂ (e₂.symm i)).val.base = e.inv.base
    rw [e₂.apply_symm_apply]
  refine ⟨e₁.symm h, e₂.symm i, Subtype.ext ?_, Subtype.ext ?_⟩
  · change (e₁.symm h).val ≫ (e₂.symm i).val = 𝟙 _
    rw [hh, hi]
    exact (PresheafedSpace.forget _).congr_map e.hom_inv_id
  · change (e₂.symm i).val ≫ (e₁.symm h).val = 𝟙 _
    rw [hi, hh]
    exact (PresheafedSpace.forget _).congr_map e.inv_hom_id

/-- Every prevariety has to be realized on the closed points with the actual sheaf. -/
private def HasSchemeModels : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] (P : Prevariety k),
    ∃ X : ReducedFiniteType k, Nonempty (P.space.toPresheafedSpace ≅ closedSpace X)

private theorem equivalence_of_models
    (hF : ComparisonFunctor.{u}) (hOpen : OpenComparison.{u})
    (hModels : HasSchemeModels.{u}) :
    Specs.SchemeFoundations.ClassicalSchemeEquivalence.ClassicalSchemeEquivalence.{u} := by
  intro k _ _
  obtain ⟨F, α, hFull, hFaithful, hMap⟩ := hF k
  let : F.Full := hFull
  let : F.Faithful := hFaithful
  let : F.EssSurj := ⟨fun P => by
    obtain ⟨X, ⟨e⟩⟩ := hModels k P
    exact ⟨X, ⟨regularIsoOfPresheafedIso (α X ≪≫ e.symm)⟩⟩⟩
  let : F.IsEquivalence := {}
  exact ⟨F.asEquivalence, α, @hMap, fun X U => by
    obtain ⟨hr, ht, hf, e, he⟩ := hOpen k X U
    obtain ⟨_, t, hbase, htmap⟩ := hMap (openInclusion X U hr ht)
    refine ⟨hr, ht, α (openObject X U hr ht) ≪≫ e, t, hbase, ?_⟩
    change ((_ ≫ e.hom) ≫ _) = _
    rw [Category.assoc, he]
    exact htmap.symm⟩

private def algebraSpectrum (A : Type u) [CommRing A] [Algebra k A]
    [IsReduced A] [Algebra.FiniteType k A] : ReducedFiniteType k where
  obj := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k A)))
  property := by
    change IsReduced (Spec (CommRingCat.of A)) ∧
      isOfFiniteTypeValue (Spec.map (CommRingCat.ofHom (algebraMap k A)))
    exact ⟨inferInstance, ⟨
      (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
        (RingHom.finiteType_algebraMap.mpr inferInstance), inferInstance⟩⟩

omit [IsAlgClosed k] in
private theorem specChartScalar {A : Type u} [CommRing A] [Algebra k A]
    (U : (Spec (CommRingCat.of A)).Opens) :
    chartScalarMap (Spec.map (CommRingCat.ofHom (algebraMap k A))) U =
      CommRingCat.ofHom ((algebraMap A (spectrumSections U)).comp (algebraMap k A)) := by
  let f := CommRingCat.ofHom (algebraMap k A)
  change (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ (Spec.map f).appLE ⊤ U _ = _
  have h := Scheme.Hom.appLE_map (Spec.map f) (U := ⊤) (V := ⊤) (V' := U)
    (by simp) (homOfLE le_top).op
  rw [← h]
  change (Scheme.ΓSpecIso _).inv ≫
    ((Spec.map f).appTop ≫ (Spec (CommRingCat.of A)).presheaf.map (homOfLE le_top).op) = _
  rw [← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality f, Category.assoc]
  rfl

omit [IsAlgClosed k] in
private theorem presentedSet_quotient {n : ℕ} (Z : AlgebraicSet k n) :
    presentedSet (Ideal.Quotient.mkₐ k (MvPolynomial.vanishingIdeal k Z.carrier)) = Z := by
  obtain ⟨I, hI⟩ := Z.isZeroLocus
  suffices MvPolynomial.zeroLocus k (MvPolynomial.vanishingIdeal k Z.carrier) = Z.carrier by
    cases Z
    dsimp [presentedSet, AlgebraicSet.ofIdeal]
    congr 1
    rw [Ideal.Quotient.mkₐ_ker]
    exact this
  apply le_antisymm _ (MvPolynomial.zeroLocus_vanishingIdeal_le _)
  rw [← hI]
  exact MvPolynomial.zeroLocus_anti_mono
    (MvPolynomial.le_zeroLocus_iff_le_vanishingIdeal.mp le_rfl)

private instance coordinateReduced {n : ℕ} (Z : AlgebraicSet k n) :
    IsReduced Z.CoordinateRing := by
  apply (Ideal.isRadical_iff_quotient_reduced _).mp
  obtain ⟨I, hI⟩ := Z.isZeroLocus
  rw [← hI, MvPolynomial.vanishingIdeal_zeroLocus_eq_radical]
  exact Ideal.radical_isRadical _

private def spectrumChart {A : Type u} [CommRing A] [Algebra k A]
    [IsReduced A] [Algebra.FiniteType k A] {n : ℕ}
    (π : MvPolynomial (Fin n) k →ₐ[k] A) (hπ : Function.Surjective π) :
    affineModel (presentedSet π) ≅ closedSpace (algebraSpectrum (k := k) A) := by
  let X := algebraSpectrum (k := k) A
  let h := (AffineClosedPointComparison.closed_point_topology π hπ).1.choose
  have hh := (AffineClosedPointComparison.closed_point_topology π hπ).1.choose_spec
  let e := (AffineClosedPointComparison.section_comparison π hπ).choose
  have he := (AffineClosedPointComparison.section_comparison π hπ).choose_spec
  let H : (affineModel (presentedSet π)).carrier ≅ (closedSpace X).carrier :=
    TopCat.isoOfHomeo h
  let F : Opens (PrimeSpectrum A) ⥤ Opens (presentedSet π).Points := {
    obj := classicalOpen π hπ
    map f := homOfLE (fun _ hx => f.le hx) }
  let G := ambientOpens X.obj.left
  let R := Specs.SchemeFoundations.ClassicalRegularSheaf.regularPresheaf (presentedSet π)
  let S := algebraPresheaf X.obj.hom
  have hOpen (V : Opens (closedPoints (PrimeSpectrum A))) :
      (F.obj (G.obj V)) = (Opens.map H.hom).obj V := by
    ext x
    change spectrumPoint π hπ x ∈ G.obj V ↔ h x ∈ V
    rw [← hh x]
    exact mem_ambientOpens X.obj.left V (h x)
  let component (U : Opens (PrimeSpectrum A)) :
      S.obj (op U) ≅ R.obj (op (F.obj U)) := by
    let a : S.obj (op U) ≃ₐ[k] R.obj (op (F.obj U)) :=
      { e U with
        commutes' := fun c => by
          change e U (chartScalarMap (Spec.map (CommRingCat.ofHom (algebraMap k A))) U c) = _
          rw [specChartScalar]
          exact he.2.1 U c }
    exact CommAlgCat.isoMk a
  let comparisons : S ≅ F.op ⋙ R := NatIso.ofComponents
    (fun U => component U.unop) (by
      intro U V f
      apply CommAlgCat.hom_ext
      ext z
      change e V.unop ((Spec.structureSheaf A).presheaf.map f z) =
        AlgebraicSet.restrict (fun _ hx => f.unop.le hx) (e U.unop z)
      exact he.2.2 U.unop V.unop f.unop.le z)
  let hFunctors : G ⋙ F ≅ Opens.map H.hom :=
    NatIso.ofComponents (fun U => eqToIso (hOpen U)) (fun _ => Subsingleton.elim _ _)
  let nIso : (closedSpace X).presheaf ≅ H.hom _* (affineModel (presentedSet π)).presheaf :=
    Functor.isoWhiskerLeft G.op comparisons ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (NatIso.op hFunctors.symm) R
  exact PresheafedSpace.isoOfComponents H nIso.symm

/-- An affine chart is the restricted structure sheaf of the spectrum of its coordinate ring. -/
private theorem affineSchemeModel {n : ℕ} (Z : AlgebraicSet k n) :
    ∃ X : ReducedFiniteType k, IsAffine X.obj.left ∧ Nonempty (affineModel Z ≅ closedSpace X) := by
  exact ⟨algebraSpectrum Z.CoordinateRing,
    inferInstanceAs (IsAffine (Spec (CommRingCat.of Z.CoordinateRing))), ⟨
    eqToIso (congrArg affineModel (presentedSet_quotient Z).symm) ≪≫
      spectrumChart _ (Ideal.Quotient.mkₐ_surjective k _)⟩⟩

section Completion

private abbrev completion : TopCat.{u} ⥤ TopCat.{u} := topToLocale ⋙ Locale.pt

private abbrev pointInCompletion (T : TopCat.{u}) : T ⟶ completion.obj T :=
  Locale.adjunctionTopToLocalePT.unit.app T

private def completedOpen (T : TopCat.{u}) (U : Opens T) : Opens (completion.obj T) :=
  ⟨{p : Locale.PT (Opens T) | p U}, U, rfl⟩

private theorem completedOpen_preimage (T : TopCat.{u}) (U : Opens T) :
    (Opens.map (pointInCompletion T)).obj (completedOpen T U) = U := rfl

private theorem completedOpen_surjective (T : TopCat.{u}) :
    Function.Surjective (completedOpen T) := by
  intro U
  obtain ⟨V, hV⟩ := U.isOpen
  exact ⟨V, Opens.ext hV⟩

private theorem completion_map_apply {T S : TopCat.{u}} (f : T ⟶ S)
    (p : Locale.PT (Opens T)) (U : Opens S) :
    (show Locale.PT (Opens S) from completion.map f p) U ↔ p ((Opens.map f).obj U) := Iff.rfl

private def attachedClosedSet (T : TopCat.{u}) (p : Locale.PT (Opens T)) : Set T :=
  (↑(sSup {U : Opens T | ¬ p U}) : Set T)ᶜ

private theorem attachedClosedSet_closed (T : TopCat.{u}) (p : Locale.PT (Opens T)) :
    IsClosed (attachedClosedSet T p) :=
  (sSup {U : Opens T | ¬ p U}).isOpen.isClosed_compl

private theorem attachedClosedSet_meets (T : TopCat.{u}) (p : Locale.PT (Opens T)) (U : Opens T) :
    p U ↔ (attachedClosedSet T p ∩ (U : Set T)).Nonempty := by
  classical
  constructor
  · intro hp
    by_contra hm
    have hle : U ≤ sSup {V : Opens T | ¬ p V} := by
      intro x hx
      by_contra h
      exact hm ⟨x, h, hx⟩
    have hh := OrderHomClass.monotone p hle hp
    rw [map_sSup, sSup_Prop_eq] at hh
    obtain ⟨_, ⟨V, hV, rfl⟩, hy⟩ := hh
    exact hV hy
  · rintro ⟨x, hx, hxU⟩
    by_contra h
    exact hx (Opens.mem_sSup.mpr ⟨U, h, hxU⟩)

private theorem attachedClosedSet_irreducible (T : TopCat.{u}) (p : Locale.PT (Opens T)) :
    IsIrreducible (attachedClosedSet T p) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨x, hx, _⟩ := (attachedClosedSet_meets T p ⊤).mp
      (show p ⊤ from by rw [map_top]; trivial)
    exact ⟨x, hx⟩
  · intro U V hU hV hSU hSV
    let U' : Opens T := ⟨U, hU⟩
    let V' : Opens T := ⟨V, hV⟩
    exact (attachedClosedSet_meets T p (U' ⊓ V')).mp (by
      rw [map_inf]
      exact ⟨(attachedClosedSet_meets T p U').mpr hSU,
        (attachedClosedSet_meets T p V').mpr hSV⟩)

private theorem completion_injective (T : TopCat.{u}) [T0Space T] :
    Function.Injective (pointInCompletion T) := by
  intro x y h
  apply Inseparable.eq
  rw [inseparable_iff_forall_isOpen]
  intro U hU
  exact iff_of_eq (congrArg (fun p : Locale.PT (Opens T) => p ⟨U, hU⟩) h)

private theorem completion_surjective (T : TopCat.{u}) [QuasiSober T] :
    Function.Surjective (pointInCompletion T) := by
  intro p
  obtain ⟨x, hx⟩ := QuasiSober.sober (attachedClosedSet_irreducible T p)
    (attachedClosedSet_closed T p)
  refine ⟨x, FrameHom.ext fun U => propext ?_⟩
  exact (hx.mem_open_set_iff U.isOpen).trans (attachedClosedSet_meets T p U).symm

private theorem pointInCompletion_inducing (T : TopCat.{u}) :
    IsInducing (pointInCompletion T) := by
  constructor
  apply TopologicalSpace.ext
  funext U
  apply propext
  rw [isOpen_induced_iff]
  constructor
  · intro hU
    exact ⟨completedOpen T ⟨U, hU⟩, (completedOpen T ⟨U, hU⟩).isOpen, rfl⟩
  · rintro ⟨V, hV, rfl⟩
    exact hV.preimage (pointInCompletion T).hom.continuous

private def completionHomeo (T : TopCat.{u}) [T0Space T] [QuasiSober T] :
    T ≃ₜ completion.obj T :=
  (Equiv.ofBijective (pointInCompletion T)
    ⟨completion_injective T, completion_surjective T⟩).toHomeomorphOfIsInducing
      (pointInCompletion_inducing T)

private theorem imageOpen_inf {T S : TopCat.{u}} {f : T ⟶ S}
    (h : IsOpenEmbedding f) (U V : Opens T) :
    h.functor.obj (U ⊓ V) = h.functor.obj U ⊓ h.functor.obj V :=
  Opens.ext (Set.image_inter h.injective)

private theorem imageOpen_sSup {T S : TopCat.{u}} {f : T ⟶ S}
    (h : IsOpenEmbedding f) (A : Set (Opens T)) :
    h.functor.obj (sSup A) = sSup (h.functor.obj '' A) := by
  apply Opens.ext
  ext y
  change y ∈ f '' (↑(sSup A) : Set T) ↔ y ∈ sSup (h.functor.obj '' A)
  rw [Opens.mem_sSup]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨U, hU, hxU⟩ := Opens.mem_sSup.mp hx
    exact ⟨h.functor.obj U, ⟨U, hU, rfl⟩, x, hxU, rfl⟩
  · rintro ⟨_, ⟨U, hU, rfl⟩, x, hx, rfl⟩
    exact ⟨x, Opens.mem_sSup.mpr ⟨U, hU, hx⟩, rfl⟩

private theorem imageOpen_preimage {T S : TopCat.{u}} {f : T ⟶ S}
    (h : IsOpenEmbedding f) (U : Opens S) :
    h.functor.obj ((Opens.map f).obj U) = U ⊓ h.functor.obj ⊤ :=
  Opens.ext (by
    change f '' (f ⁻¹' (U : Set S)) = (U : Set S) ∩ f '' Set.univ
    rw [Set.image_preimage_eq_inter_range, Set.image_univ])

private def restrictCompletionPoint {T S : TopCat.{u}} {f : T ⟶ S}
    (h : IsOpenEmbedding f) (p : Locale.PT (Opens S)) (hp : p (h.functor.obj ⊤)) :
    Locale.PT (Opens T) where
  toFun U := p (h.functor.obj U)
  map_top' := propext ⟨fun _ => trivial, fun _ => hp⟩
  map_inf' U V := by rw [imageOpen_inf, map_inf]
  map_sSup' A := by
    rw [imageOpen_sSup, map_sSup, Set.image_image]

private theorem completedImage {T S : TopCat.{u}} {f : T ⟶ S}
    (h : IsOpenEmbedding f) (U : Opens T) :
    completion.map f '' (completedOpen T U : Set (completion.obj T)) =
      completedOpen S (h.functor.obj U) := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact (completion_map_apply f q _).mpr (by
      rw [Opens.map_functor_eq' _ h]
      exact hq)
  · intro hp
    let p' : Locale.PT (Opens S) := p
    change p' (h.functor.obj U) at hp
    have hpTop := OrderHomClass.monotone p' ((h.functor.map (homOfLE (show U ≤ ⊤ from le_top))).le) hp
    refine ⟨restrictCompletionPoint h p' hpTop, hp, ?_⟩
    change (show Locale.PT (Opens S) from completion.map f (restrictCompletionPoint h p' hpTop)) = p'
    apply FrameHom.ext
    intro V
    apply propext
    change p' (h.functor.obj ((Opens.map f).obj V)) ↔ p' V
    rw [imageOpen_preimage, map_inf]
    exact and_iff_left hpTop

private theorem completion_openEmbedding {T S : TopCat.{u}} {f : T ⟶ S}
    (h : IsOpenEmbedding f) : IsOpenEmbedding (completion.map f) := by
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap (completion.map f).hom.continuous
  · intro p q hpq
    change (show Locale.PT (Opens T) from p) = (show Locale.PT (Opens T) from q)
    apply FrameHom.ext
    intro U
    have hPoint := congrArg (fun r : Locale.PT (Opens S) => r (h.functor.obj U)) hpq
    change (show Locale.PT (Opens T) from p) ((Opens.map f).obj (h.functor.obj U)) =
      (show Locale.PT (Opens T) from q) ((Opens.map f).obj (h.functor.obj U)) at hPoint
    rw [Opens.map_functor_eq' _ h] at hPoint
    exact hPoint
  · intro V hV
    obtain ⟨U, hU⟩ := completedOpen_surjective T ⟨V, hV⟩
    have hset := congrArg (fun W : Opens (completion.obj T) => (W : Set (completion.obj T))) hU
    change (completedOpen T U : Set (completion.obj T)) = V at hset
    rw [← hset, completedImage h U]
    exact (completedOpen S _).isOpen

end Completion

section ExtendPresheaf

open TopCat.Presheaf

variable {C : Type (u + 1)} [Category.{u} C]

private def extendPresheaf (X : PresheafedSpace.{u,u+1,u} C) :
    PresheafedSpace.{u,u+1,u} C where
  carrier := completion.obj X.carrier
  presheaf := pointInCompletion X.carrier _* X.presheaf

private def extendMap {X Y : PresheafedSpace.{u,u+1,u} C} (f : X ⟶ Y) :
    extendPresheaf X ⟶ extendPresheaf Y where
  base := completion.map f.base
  c := (pushforward C (pointInCompletion Y.carrier)).map f.c ≫
    (pushforwardEq (Locale.adjunctionTopToLocalePT.unit.naturality f.base) X.presheaf).hom

private theorem extendMap_isIso {X Y : PresheafedSpace.{u,u+1,u} C} (f : X ⟶ Y)
    [IsIso f] : IsIso (extendMap f) := by
  let : IsIso (extendMap f).base := inferInstanceAs (IsIso (completion.map f.base))
  let : IsIso (extendMap f).c := by
    let : IsIso f.c := inferInstance
    change IsIso ((pushforward C (pointInCompletion Y.carrier)).map f.c ≫
      (pushforwardEq (Locale.adjunctionTopToLocalePT.unit.naturality f.base) X.presheaf).hom)
    infer_instance
  exact PresheafedSpace.isIso_of_components _

private theorem extendMap_open {X Y : PresheafedSpace.{u,u+1,u} C}
    (f : X ⟶ Y) [h : PresheafedSpace.IsOpenImmersion f] :
    PresheafedSpace.IsOpenImmersion (extendMap f) := by
  let hbase := completion_openEmbedding h.base_open
  refine ⟨hbase, fun U => ?_⟩
  obtain ⟨V, rfl⟩ := completedOpen_surjective X.carrier U
  have hImage : hbase.functor.obj (completedOpen X.carrier V) =
      completedOpen Y.carrier (h.base_open.functor.obj V) :=
    Opens.ext (completedImage h.base_open V)
  change IsIso ((extendMap f).c.app (op (hbase.functor.obj (completedOpen X.carrier V))))
  rw [hImage]
  let W := op (completedOpen Y.carrier (h.base_open.functor.obj V))
  change IsIso (((pushforward C (pointInCompletion Y.carrier)).map f.c ≫
    (pushforwardEq (Locale.adjunctionTopToLocalePT.unit.naturality f.base) X.presheaf).hom).app W)
  rw [NatTrans.comp_app, pushforward_map_app']
  let : IsIso (f.c.app (op ((Opens.map (pointInCompletion Y.carrier)).obj W.unop))) := by
    change IsIso (f.c.app (op ((Opens.map (pointInCompletion Y.carrier)).obj
      (completedOpen Y.carrier (h.base_open.functor.obj V)))))
    rw [completedOpen_preimage]
    infer_instance
  infer_instance

private def extendIso {X Y : PresheafedSpace.{u,u+1,u} C} (e : X ≅ Y) :
    extendPresheaf X ≅ extendPresheaf Y :=
  letI := extendMap_isIso e.hom
  asIso (extendMap e.hom)

end ExtendPresheaf

private def algebraSpace (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k)) :
    PresheafedSpace.{u,u+1,u} (CommAlgCat.{u} k) :=
  ⟨X.carrier, algebraPresheaf p⟩

private def completionOfClosedSpace (X : ReducedFiniteType k) :
    algebraSpace X.obj.left X.obj.hom ≅ extendPresheaf (closedSpace X) := by
  let T := X.obj.left.carrier
  let S := (closedSpace X).carrier
  let c : Opens T ≃o Opens S := (FiniteTypeClosedPoints.closed_points_opens_order_iso k X.obj.left X.obj.hom
    X.property.2.1).choose
  have hc := (FiniteTypeClosedPoints.closed_points_opens_order_iso k X.obj.left X.obj.hom
    X.property.2.1).choose_spec
  let e : Locale.PT (Opens T) ≃ Locale.PT (Opens S) :=
    { toFun := fun p => p.comp (CompleteLatticeHom.OrderIso.toCompleteLatticeHom c.symm : FrameHom _ _)
      invFun := fun p => p.comp (CompleteLatticeHom.OrderIso.toCompleteLatticeHom c : FrameHom _ _)
      left_inv := fun p => FrameHom.ext fun U => congrArg p (c.symm_apply_apply U)
      right_inv := fun p => FrameHom.ext fun U => congrArg p (c.apply_symm_apply U) }
  let a : T ≃ completion.obj S := (completionHomeo T).toEquiv.trans e
  have ha (U : Opens S) :
      a ⁻¹' (completedOpen S U : Set (completion.obj S)) = (c.symm U : Set T) := rfl
  have haInd : IsInducing a := by
    constructor
    apply TopologicalSpace.ext
    funext U
    apply propext
    rw [isOpen_induced_iff]
    constructor
    · intro hU
      let V : Opens T := ⟨U, hU⟩
      refine ⟨completedOpen S (c V), (completedOpen S _).isOpen, ?_⟩
      rw [ha, c.symm_apply_apply]
      rfl
    · rintro ⟨V, hV, rfl⟩
      obtain ⟨W, hW⟩ := completedOpen_surjective S ⟨V, hV⟩
      have hh := congrArg (fun U : Opens (completion.obj S) => (U : Set (completion.obj S))) hW
      change (completedOpen S W : Set (completion.obj S)) = V at hh
      rw [← hh, ha]
      exact (c.symm W).isOpen
  let H := TopCat.isoOfHomeo (X := T) (Y := completion.obj S) (a.toHomeomorphOfIsInducing haInd)
  let G := ambientOpens X.obj.left
  have hAmbient (U : Opens S) : G.obj U = c.symm U := by
    apply c.injective
    rw [c.apply_symm_apply]
    exact (hc (G.obj U)).trans ((closedInclusion_inducing X.obj.left).map_functorObj U)
  have hOpens (U : Opens (completion.obj S)) :
      (Opens.map H.hom).obj U = G.obj ((Opens.map (pointInCompletion S)).obj U) := by
    obtain ⟨V, rfl⟩ := completedOpen_surjective S U
    rw [completedOpen_preimage, hAmbient]
    exact Opens.ext (ha V)
  let nIso : Opens.map H.hom ≅ Opens.map (pointInCompletion S) ⋙ G :=
    NatIso.ofComponents (fun U => eqToIso (hOpens U)) (fun _ => Subsingleton.elim _ _)
  exact PresheafedSpace.isoOfComponents H
    (Functor.isoWhiskerRight (NatIso.op nIso.symm) (algebraPresheaf X.obj.hom))

private theorem completion_cover (T : TopCat.{u}) {ι : Type*} (U : ι → Opens T)
    (h : ∀ x : T, ∃ i, x ∈ U i) :
    ∀ p : completion.obj T, ∃ i, p ∈ completedOpen T (U i) := by
  have htop : (⨆ i, U i) = ⊤ := by
    ext x
    exact ⟨fun _ => trivial, fun _ => Opens.mem_iSup.mpr (h x)⟩
  intro p
  let q : Locale.PT (Opens T) := p
  change ∃ i, q (U i)
  rw [← iSup_Prop_eq, ← map_iSup, htop, map_top]
  trivial

private theorem extendAffineChart {P : Prevariety k} (i : Fin P.chartCount) :
    ∃ (X : ReducedFiniteType k), IsAffine X.obj.left ∧
      ∃ (f : algebraSpace X.obj.left X.obj.hom ⟶ extendPresheaf P.space.toPresheafedSpace),
        PresheafedSpace.IsOpenImmersion f ∧
        Set.range f.base =
          (completedOpen (P.space : TopCat) ((P.chart i).isOpenImmersion.base_open.functor.obj ⊤) :
            Set (completion.obj (P.space : TopCat))) := by
  obtain ⟨X, hX, ⟨e⟩⟩ := affineSchemeModel (P.chart i).algebraicSet
  let j := (P.chart i).embedding
  let : PresheafedSpace.IsOpenImmersion j := (P.chart i).isOpenImmersion
  let E := completionOfClosedSpace X ≪≫ (extendIso e).symm
  let : PresheafedSpace.IsOpenImmersion (extendMap j) := extendMap_open j
  let : PresheafedSpace.IsOpenImmersion E.hom := inferInstance
  refine ⟨X, hX, E.hom ≫ extendMap j, inferInstance, ?_⟩
  change Set.range ((extendMap j).base ∘ E.hom.base) = _
  have hRange := (TopCat.homeoOfIso ((PresheafedSpace.forget _).mapIso E)).surjective.range_comp
    (extendMap j).base
  refine hRange.trans ?_
  have hImage := completedImage (f := j.base) (P.chart i).isOpenImmersion.base_open ⊤
  rwa [show (completedOpen (affineModel (P.chart i).algebraicSet).carrier ⊤ :
      Set (completion.obj (affineModel (P.chart i).algebraicSet).carrier)) = Set.univ by
    ext p
    change (show Locale.PT (Opens (affineModel (P.chart i).algebraicSet).carrier) from p) ⊤ ↔ True
    rw [map_top]
    rfl, Set.image_univ] at hImage

private abbrev forgetAlgebra (k : Type u) [Field k] :=
  (forget₂ (CommAlgCat.{u} k) CommRingCat.{u}).mapPresheaf

omit [IsAlgClosed k] in
private theorem forgetAlgebra_open {S T : PresheafedSpace.{u,u+1,u} (CommAlgCat.{u} k)}
    (f : S ⟶ T) [hf : PresheafedSpace.IsOpenImmersion f] :
    PresheafedSpace.IsOpenImmersion ((forgetAlgebra k).map f) := by
  refine ⟨hf.base_open, fun U => ?_⟩
  change IsIso ((forget₂ (CommAlgCat k) CommRingCat).map
    (f.c.app (op (hf.base_open.functor.obj U))))
  infer_instance

omit [IsAlgClosed k] in
private theorem ringSheaf_of_algebraSheaf
    (S : SheafedSpace.{u+1,u,u} (CommAlgCat.{u} k)) :
    ((forgetAlgebra k).obj S.toPresheafedSpace).presheaf.IsSheaf := by
  let : PreservesLimits (forget (CommAlgCat.{u} k)) := forgetPreservesLimits
  have h : TopCat.Presheaf.IsSheaf (S.presheaf ⋙ forget (CommAlgCat k)) :=
    (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget (CommAlgCat k)) S.presheaf).mp S.IsSheaf
  exact (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget CommRingCat) _).mpr h

private def scalarMorphism {X : Scheme.{u}} (f : CommRingCat.of k ⟶ Γ(X, ⊤)) :
    X ⟶ Spec (CommRingCat.of k) :=
  X.toSpecΓ ≫ Spec.map f

omit [IsAlgClosed k] in
private theorem scalarMorphism_app {X : Scheme.{u}} (f : CommRingCat.of k ⟶ Γ(X, ⊤))
    (U : X.Opens) :
    chartScalarMap (scalarMorphism f) U = f ≫ X.presheaf.map (homOfLE le_top).op := by
  unfold chartScalarMap
  rw [← Scheme.Hom.appLE_map (scalarMorphism f) (U := ⊤) (V := ⊤)
    (by simp) (homOfLE le_top).op]
  change (Scheme.ΓSpecIso _).inv ≫
    (((scalarMorphism f).appTop ≫ X.presheaf.map (𝟙 (op ⊤))) ≫
      X.presheaf.map (homOfLE le_top).op) = _
  rw [CategoryTheory.Functor.map_id, Category.comp_id]
  rw [← Category.assoc]
  congr 1
  rw [scalarMorphism, Scheme.Hom.comp_appTop, Scheme.toSpecΓ_appTop,
    ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]

omit [IsAlgClosed k] in
/-- A finite affine atlas of a sheaf of algebras equips its underlying ringed space with a
reduced finite-type scheme structure and preserves the given scalar action on every open. -/
private theorem schemeOfAlgebraAtlas
    (S : SheafedSpace.{u+1,u,u} (CommAlgCat.{u} k)) {I : Type} [Finite I]
    (X : I → ReducedFiniteType k) (ha : ∀ i, IsAffine (X i).obj.left)
    (f : ∀ i, algebraSpace (X i).obj.left (X i).obj.hom ⟶ S.toPresheafedSpace)
    (hf : ∀ i, PresheafedSpace.IsOpenImmersion (f i))
    (hc : ∀ x : S, ∃ i y, (f i).base y = x) :
    ∃ Z : ReducedFiniteType k,
      Nonempty (S.toPresheafedSpace ≅ algebraSpace Z.obj.left Z.obj.hom) := by
  let R : SheafedSpace CommRingCat.{u} := ⟨_, ringSheaf_of_algebraSheaf S⟩
  let g (i : I) : (X i).obj.left.toPresheafedSpace ⟶ R.toPresheafedSpace :=
    (forgetAlgebra k).map (f i)
  let hg (i : I) : PresheafedSpace.IsOpenImmersion (g i) :=
    let := hf i
    forgetAlgebra_open (f i)
  let L : LocallyRingedSpace.{u} := ⟨R, fun x => by
    obtain ⟨i, y, rfl⟩ := hc x
    let := hg i
    let e := asIso ((g i).stalkMap y)
    exact e.symm.commRingCatIsoToRingEquiv.isLocalRing⟩
  let j (i : I) : (X i).obj.left.toLocallyRingedSpace ⟶ L :=
    ⟨g i, fun y => by
      let := hg i
      let e := asIso ((g i).stalkMap y)
      exact isLocalHom_of_leftInverse e.inv.hom (fun r => by
        exact ConcreteCategory.congr_hom e.hom_inv_id r)⟩
  let hj (i : I) : LocallyRingedSpace.IsOpenImmersion (j i) := hg i
  let Y : Scheme.{u} :=
    { toLocallyRingedSpace := L
      local_affine := fun x => by
        obtain ⟨i, y, rfl⟩ := hc x
        let := hj i
        let := ha i
        let U := (hj i).base_open.functor.obj ⊤
        have hU : (f i).base y ∈ U := ⟨y, trivial, rfl⟩
        let ir := L.ofRestrict (Opens.isOpenEmbedding U)
        let : LocallyRingedSpace.IsOpenImmersion ir := inferInstance
        let e : (X i).obj.left.toLocallyRingedSpace ≅ L.restrict (Opens.isOpenEmbedding U) := by
          apply LocallyRingedSpace.isoOfSheafedSpaceIso
          apply SheafedSpace.isoMk
          apply PresheafedSpace.IsOpenImmersion.isoOfRangeEq (g i) ir.toHom
          change Set.range (g i).base = Set.range U.inclusion'
          rw [U.set_range_inclusion']
          exact Set.image_univ.symm
        exact ⟨⟨U, hU⟩, Γ((X i).obj.left, ⊤),
          ⟨e.symm ≪≫ Scheme.forgetToLocallyRingedSpace.mapIso (X i).obj.left.isoSpec⟩⟩ }
  let q : CommRingCat.of k ⟶ Γ(Y, ⊤) :=
    CommRingCat.ofHom (algebraMap k (S.presheaf.obj (op ⊤)))
  let p := scalarMorphism q
  have hp (U : Y.Opens) : chartScalarMap p U =
      CommRingCat.ofHom (algebraMap k (S.presheaf.obj (op U))) := by
    rw [scalarMorphism_app]
    apply CommRingCat.hom_ext
    ext x
    exact ((S.presheaf.map (homOfLE le_top).op).hom.commutes x)
  let gY (i : I) : (X i).obj.left ⟶ Y := ⟨j i⟩
  have hpChart (i : I) : gY i ≫ p = (X i).obj.hom := by
    apply (cancel_mono (Spec (CommRingCat.of k)).toSpecΓ).mp
    rw [Scheme.toSpecΓ_naturality, Scheme.toSpecΓ_naturality]
    have hh : (gY i ≫ p).appTop = (X i).obj.hom.appTop := by
      apply (cancel_epi (Scheme.ΓSpecIso (CommRingCat.of k)).inv).mp
      rw [Scheme.Hom.comp_appTop, ← Category.assoc]
      have htop (Z : Scheme.{u}) (p' : Z ⟶ Spec (CommRingCat.of k)) :
          (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ p'.appTop = chartScalarMap p' ⊤ := by
        change (Scheme.ΓSpecIso _).inv ≫ p'.appTop = (Scheme.ΓSpecIso _).inv ≫
          (p'.appTop ≫ Z.presheaf.map (𝟙 (op ⊤)))
        rw [CategoryTheory.Functor.map_id, Category.comp_id]
      rw [htop Y p, htop (X i).obj.left (X i).obj.hom, hp]
      apply CommRingCat.hom_ext
      ext x
      exact ((f i).c.app (op ⊤)).hom.commutes x
    rw [hh]
  let C : Y.OpenCover := Scheme.Cover.mkOfCovers I (fun i => (X i).obj.left) gY hc hj
  have hRed : IsReduced Y :=
    (IsReduced.iff_of_openCover Y C).mpr fun i => (X i).property.1
  have hLoc : LocallyOfFiniteType p := by
    apply IsZariskiLocalAtSource.of_openCover (P := @LocallyOfFiniteType) C
    intro i
    change LocallyOfFiniteType (gY i ≫ p)
    rw [hpChart]
    exact (X i).property.2.1
  let : CompactSpace Y := by
    let : ∀ i, CompactSpace (C.X i) := fun i => by
      change CompactSpace (X i).obj.left
      let := ha i
      infer_instance
    let : Finite C.I₀ := inferInstanceAs (Finite I)
    exact C.compactSpace
  let Z : ReducedFiniteType k := ⟨Over.mk p, hRed, hLoc, inferInstanceAs (QuasiCompact p)⟩
  refine ⟨Z, ⟨PresheafedSpace.isoOfComponents (Iso.refl _) ?_⟩⟩
  change S.presheaf ≅ algebraPresheaf p
  let a (U : Y.Opens) : S.presheaf.obj (op U) ≃ₐ[k] (algebraPresheaf p).obj (op U) :=
    { RingEquiv.refl _ with
      commutes' := fun x => by
        change algebraMap k (S.presheaf.obj (op U)) x = chartScalarMap p U x
        rw [hp]
        rfl }
  exact NatIso.ofComponents (fun U => CommAlgCat.isoMk (a U.unop)) (by
    intro U V i
    apply CommAlgCat.hom_ext
    ext s
    rfl)

private theorem prevarietyT1 (P : Prevariety k) : T1Space P.space := by
  apply t1Space_iff_specializes_imp_eq.mpr
  intro x y h
  obtain ⟨i, z, rfl⟩ := P.covers y
  let j := (P.chart i).embedding.base
  let hj := (P.chart i).isOpenImmersion.base_open
  obtain ⟨w, rfl⟩ := h.mem_open hj.isOpen_range (show j z ∈ Set.range j from ⟨z, rfl⟩)
  obtain ⟨A, _, ⟨e⟩⟩ := affineSchemeModel (P.chart i).algebraicSet
  let T := (PresheafedSpace.forget (CommAlgCat k)).obj (closedSpace A)
  let : T1Space T := ⟨fun x => by
    let z : closedPoints A.obj.left := x
    have hz : IsClosed ({z.val} : Set A.obj.left) := z.property
    have hset : Subtype.val ⁻¹' ({z.val} : Set A.obj.left) = ({z} : Set (closedPoints A.obj.left)) := by
      rw [← Set.image_singleton, Set.preimage_image_eq _ Subtype.val_injective]
    change IsClosed ({z} : Set (closedPoints A.obj.left))
    rw [← hset]
    exact hz.preimage continuous_subtype_val⟩
  let H := TopCat.homeoOfIso ((PresheafedSpace.forget _).mapIso e)
  let : T1Space (affineModel (P.chart i).algebraicSet).carrier := H.isEmbedding.t1Space
  exact congrArg j (Specializes.eq (hj.isInducing.specializes_iff.mp h))

private theorem completion_specializes {T : TopCat.{u}} (p : Locale.PT (Opens T))
    {x : T} (hx : x ∈ attachedClosedSet T p) :
    (show completion.obj T from p) ⤳ pointInCompletion T x := by
  apply specializes_iff_forall_open.mpr
  intro U hU h
  obtain ⟨V, rfl⟩ := (Locale.PT.isOpen_iff _ U).mp hU
  exact (attachedClosedSet_meets T p V).mpr ⟨x, hx, h⟩

private theorem pointInCompletion_closed (T : TopCat.{u}) [T1Space T] (x : T) :
    pointInCompletion T x ∈ closedPoints (completion.obj T) := by
  change IsClosed {pointInCompletion T x}
  rw [← closure_eq_iff_isClosed]
  apply Set.Subset.antisymm _ subset_closure
  intro p hp
  let q : Locale.PT (Opens T) := p
  have h := specializes_iff_mem_closure.mpr hp
  have hx (y : T) (hy : y ∈ attachedClosedSet T q) : y = x := by
    by_contra hyx
    let U : Opens T := ⟨{x}ᶜ, isClosed_singleton.isOpen_compl⟩
    have hpU : p ∈ completedOpen T U :=
      (attachedClosedSet_meets T q U).mpr ⟨y, hy, hyx⟩
    have hxU := h.mem_open (completedOpen T U).isOpen hpU
    exact (show x ∉ ({x} : Set T) from hxU) rfl
  change q = Locale.localePointOfSpacePoint T x
  apply FrameHom.ext
  intro U
  apply propext
  refine (attachedClosedSet_meets T q U).trans ?_
  constructor
  · rintro ⟨y, hy, hyU⟩
    exact hx y hy ▸ hyU
  · intro hxU
    obtain ⟨y, hy⟩ := (attachedClosedSet_irreducible T q).nonempty
    exact ⟨x, hx y hy ▸ hy, hxU⟩

private def completedClosedHomeo (T : TopCat.{u}) [T1Space T] :
    T ≃ₜ closedPoints (completion.obj T) := by
  let i (x : T) : closedPoints (completion.obj T) :=
    ⟨pointInCompletion T x, pointInCompletion_closed T x⟩
  have hi : Function.Bijective i := by
    refine ⟨fun x y h => completion_injective T (congrArg Subtype.val h), ?_⟩
    intro p
    obtain ⟨x, hx⟩ := (attachedClosedSet_irreducible T p.val).nonempty
    refine ⟨x, Subtype.ext ?_⟩
    by_contra hne
    exact IsClosed.not_specializes p.property rfl hne (completion_specializes p.val hx)
  exact (Equiv.ofBijective i hi).toHomeomorphOfIsInducing
    (IsInducing.subtypeVal.of_comp_iff.mp (pointInCompletion_inducing T))

private def restrictCompletedModel (P : Prevariety k) (Z : ReducedFiniteType k)
    (E : extendPresheaf P.space.toPresheafedSpace ≅ algebraSpace Z.obj.left Z.obj.hom) :
    P.space.toPresheafedSpace ≅ closedSpace Z := by
  let T : TopCat.{u} := P.space
  let : T1Space T := prevarietyT1 P
  let J := TopCat.homeoOfIso ((PresheafedSpace.forget _).mapIso E)
  let Jcl : closedPoints (completion.obj T) ≃ₜ closedPoints Z.obj.left :=
    J.subtype (fun x => by
      change IsClosed {x} ↔ IsClosed {J x}
      rw [← Set.image_singleton, J.isClosed_image])
  let H : T ≅ (closedSpace Z).carrier :=
    TopCat.isoOfHomeo (completedClosedHomeo T |>.trans Jcl)
  let G := ambientOpens Z.obj.left
  have hOpen (U : Opens (closedPoints Z.obj.left)) :
      (Opens.map H.hom).obj U =
        (Opens.map (pointInCompletion T)).obj ((Opens.map E.hom.base).obj (G.obj U)) := by
    ext x
    exact (mem_ambientOpens Z.obj.left U (H.hom x)).symm
  let isoOpens : Opens.map H.hom ≅ G ⋙ Opens.map E.hom.base ⋙ Opens.map (pointInCompletion T) :=
    NatIso.ofComponents (fun U => eqToIso (hOpen U)) (fun _ => Subsingleton.elim _ _)
  refine PresheafedSpace.isoOfComponents H ?_
  exact Functor.isoWhiskerRight (NatIso.op isoOpens.symm) P.space.presheaf ≪≫
    Functor.isoWhiskerLeft G.op (PresheafedSpace.sheafIsoOfIso E).symm

private theorem schemeModels : HasSchemeModels.{u} := by
  intro k _ _ P
  choose X hX f hf hRange using fun i : Fin P.chartCount => extendAffineChart (P := P) i
  let T : TopCat.{u} := P.space
  let S : SheafedSpace.{u+1,u,u} (CommAlgCat.{u} k) :=
    ⟨extendPresheaf P.space.toPresheafedSpace,
      TopCat.Sheaf.pushforward_sheaf_of_sheaf (pointInCompletion T) P.space.IsSheaf⟩
  let U (i : Fin P.chartCount) : Opens T := (P.chart i).isOpenImmersion.base_open.functor.obj ⊤
  have hU (x : T) : ∃ i, x ∈ U i := by
    obtain ⟨i, y, hy⟩ := P.covers x
    exact ⟨i, y, trivial, hy⟩
  have hc (p : S) : ∃ i y, (f i).base y = p := by
    obtain ⟨i, hi⟩ := completion_cover T U hU p
    have hm : p ∈ Set.range (f i).base := (hRange i).symm ▸ hi
    obtain ⟨y, hy⟩ := hm
    exact ⟨i, y, hy⟩
  obtain ⟨Z, ⟨E⟩⟩ := schemeOfAlgebraAtlas S X hX f hf hc
  exact ⟨Z, ⟨restrictCompletedModel P Z E⟩⟩

theorem classical_scheme_equivalence_conditional
    (hF : ComparisonFunctor.{u}) (hOpen : OpenComparison.{u}) :
    Specs.SchemeFoundations.ClassicalSchemeEquivalence.ClassicalSchemeEquivalence.{u} :=
  equivalence_of_models hF hOpen schemeModels

end SchemeFoundations.ClassicalSchemeEquivalence

universe v8_closure_2e3ce540193f36c4_u0
theorem _root_.«SchemeFoundations».«ClassicalSchemeEquivalence».«classical_scheme_equivalence» : _root_.«Specs».«SchemeFoundations».«ClassicalSchemeEquivalence».«ClassicalSchemeEquivalence».{v8_closure_2e3ce540193f36c4_u0} :=
  @_root_.«SchemeFoundations».«ClassicalSchemeEquivalence».«classical_scheme_equivalence_conditional».{v8_closure_2e3ce540193f36c4_u0} (@_root_.«SchemeFoundations».«ClassicalComparisonMorphisms».«comparison_functor».{v8_closure_2e3ce540193f36c4_u0}) (@_root_.«SchemeFoundations».«ClassicalComparisonMorphisms».«open_comparison».{v8_closure_2e3ce540193f36c4_u0})
