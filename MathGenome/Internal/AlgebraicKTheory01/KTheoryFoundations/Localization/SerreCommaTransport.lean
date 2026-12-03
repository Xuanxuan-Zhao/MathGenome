import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Localization.SerreCommaTransport
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Localization.MarkedQuotientObjects
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Localization.SerreEpicKernelComparison
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Localization.SerreKernelComparison
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.FilteredNerves
import Mathlib.CategoryTheory.Localization.Opposite
import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Kernels
import Mathlib.CategoryTheory.Limits.Preserves.Opposites
import Batteries.Tactic.OpenPrivate

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
open scoped ZeroObject

universe u

namespace KTheoryFoundations.SerreCommaTransport

open Specs.D04Marked (Usual commaValue markedValue inclusionValue)
open Specs.D04EpiKernel (Over)
open SerreQuotient (s)
open TopologyModelSpec (classifyingSpace IsWeakEquivalence)

attribute [local instance] Abelian.hasFiniteBiproducts

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {A : Type u} [SmallCategory A] [Abelian A]
variable (P : ObjectProperty A) [P.IsSerreClass]

open Specs.D04Transport (Lift liftDiagram)

variable {P} {V : SerreQuotient.Quotient P}

/-- A quotient-zero difference of ordinary maps can be killed by an inverted map. -/
private theorem equalize {X Y : A} (p q : X ⟶ Y)
    (h : (s P).map p = (s P).map q) :
    ∃ (Z : A) (t : Y ⟶ Z), IsIso ((s P).map t) ∧ p ≫ t = q ≫ t := by
  let t := cokernel.π (p - q)
  have hzero : (s P).map (p - q) = 0 := by rw [Functor.map_sub, h, sub_self]
  have ht : IsIso ((s P).map t) := by
    have := cokernel.π_of_zero hzero
    rw [← PreservesCokernel.π_iso_hom (s P) (p - q)] at this
    exact IsIso.of_isIso_comp_right _ (PreservesCokernel.iso (s P) (p - q)).hom
  refine ⟨_, t, ht, sub_eq_zero.mp ?_⟩
  rw [← Preadditive.sub_comp]
  exact cokernel.condition _

private theorem commonLift (X Y : Lift P V) :
    ∃ Z : Lift P V, Nonempty (X ⟶ Z) ∧ Nonempty (Y ⟶ Z) := by
  let f := X.mark.hom ≫ Y.mark.inv
  obtain ⟨S, g, hg⟩ := SerreQuotient.exists_representative P f
  let a := pushout.inl S.inclusion g
  let b := pushout.inr S.inclusion g
  have hi : IsIso ((s P).map S.inclusion) :=
    (SerreQuotient.isIso_map_iff P _).2 S.inclusion_mem
  have hp : IsIso ((s P).map S.projection) :=
    (SerreQuotient.isIso_map_iff P _).2 S.projection_mem
  have hsg : (s P).map S.inclusion ≫ f ≫ (s P).map S.projection = (s P).map g := by
    rw [← hg]
    exact SerreQuotient.inclusion_evaluate_projection S g
  have hg' : IsIso ((s P).map g) := by rw [← hsg]; infer_instance
  have hs := (IsPushout.of_hasPushout S.inclusion g).map (s P)
  have ha : IsIso ((s P).map a) := hs.isIso_inl_of_isIso
  have hb : IsIso ((s P).map b) := hs.isIso_inr_of_isIso
  let Z : Lift P V := ⟨pushout S.inclusion g, (asIso ((s P).map a)).symm ≪≫ X.mark⟩
  refine ⟨Z, ⟨⟨a, ?_⟩⟩, ⟨⟨S.projection ≫ b, ?_⟩⟩⟩
  · change (s P).map a ≫ inv ((s P).map a) ≫ X.mark.hom = X.mark.hom
    simp
  · rw [Functor.map_comp]
    have hrel : (s P).map a = f ≫ (s P).map S.projection ≫ (s P).map b := by
      apply (cancel_epi ((s P).map S.inclusion)).mp
      exact hs.w.trans (by simp only [Category.assoc, ← hsg, b])
    change ((s P).map S.projection ≫ (s P).map b) ≫
      inv ((s P).map a) ≫ X.mark.hom = Y.mark.hom
    apply (cancel_epi f).mp
    simp only [← Category.assoc, ← hrel, IsIso.hom_inv_id, Category.id_comp]
    simp [f]

private instance liftsFiltered : IsFiltered (Lift P V) where
  nonempty := by
    let := SerreQuotient.essSurj P
    exact ⟨⟨(s P).objPreimage V, (s P).objObjPreimageIso V⟩⟩
  cocone_objs X Y := by
    obtain ⟨Z, ⟨f⟩, ⟨g⟩⟩ := commonLift X Y
    exact ⟨Z, f, g, trivial⟩
  cocone_maps {X Y} p q := by
    have hw : (s P).map p.val = (s P).map q.val := (cancel_mono Y.mark.hom).mp
      (p.property.trans q.property.symm)
    obtain ⟨Z, t, ht, he⟩ := equalize p.val q.val hw
    let Z' : Lift P V := ⟨Z, (asIso ((s P).map t)).symm ≪≫ Y.mark⟩
    refine ⟨Z', ⟨t, ?_⟩, Subtype.ext he⟩
    change (s P).map t ≫ inv ((s P).map t) ≫ Y.mark.hom = Y.mark.hom
    simp


open QuillenCategory (ofSpan ofIso isoSpan ofSpan_eq_iff map_ofSpan)
open private isoSpan_comp from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.QuillenCategory
open private induced_eq_map from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Localization.MarkedQuotientObjects

section Stage

variable {EA : ExactStructure A}
variable {ED : ExactStructure (SerreQuotient.Quotient P)}
variable {hs : EA.IsExactFunctor ED (s P)}

private abbrev Qs (hs : EA.IsExactFunctor ED (s P)) := QuillenCategory.map hs

/-- An arrow between isomorphism markings is exactly a span compatible in the quotient. -/
private theorem graph_comp_span_iff {D : Type u} [SmallCategory D] [Abelian D]
    {E : ExactStructure D} {V X Y : D} (x : X ≅ V) (y : Y ≅ V)
    (S : QuillenCategory.Span E X Y) :
    (ofIso (A := E) (X := ⟨V⟩) (Y := ⟨X⟩) x.symm).hom ≫ ofSpan S =
      (ofIso (A := E) (X := ⟨V⟩) (Y := ⟨Y⟩) y.symm).hom ↔
      S.l ≫ x.hom = S.r ≫ y.hom := by
  change ofSpan (isoSpan (A := E) x.symm) ≫ ofSpan S =
    ofSpan (isoSpan (A := E) y.symm) ↔ _
  rw [isoSpan_comp, ofSpan_eq_iff]
  constructor
  · rintro ⟨e, hl, hr⟩
    have h₁ : e.hom = S.l ≫ x.hom := by simpa [isoSpan] using hl
    have h₂ : e.hom ≫ y.inv = S.r := hr
    calc
      _ = e.hom := h₁.symm
      _ = (e.hom ≫ y.inv) ≫ y.hom := by simp
      _ = _ := congrArg (fun t : S.apex ⟶ Y => t ≫ y.hom) h₂
  · intro hw
    let f := S.l ≫ x.hom
    have : Epi S.l := E.epi_of_admissibleEpi S.wl
    have : Mono S.r := E.mono_of_admissibleMono S.wr
    have : Epi f := inferInstance
    have : Mono f := by
      change Mono (S.l ≫ x.hom)
      rw [hw]
      infer_instance
    have : IsIso f := isIso_of_mono_of_epi f
    refine ⟨asIso f, by simp [isoSpan, f], ?_⟩
    change f ≫ y.inv = S.r
    dsimp [f]
    rw [hw, Category.assoc, Iso.hom_inv_id, Category.comp_id]

private def ordinaryMark (N : Lift P V) (X : Over P N.obj EA) : (s P).obj X.obj ≅ V :=
  (@asIso _ _ _ _ ((s P).map X.hom) X.inverted) ≪≫ N.mark

private def stageMark (hs : EA.IsExactFunctor ED (s P))
    (N : Lift P V) (X : Over P N.obj EA) : markedValue (Qs hs) V :=
  ⟨StructuredArrow.mk
    (ofIso (A := ED) (X := ⟨V⟩) (Y := (Qs hs).obj ⟨X.obj⟩) (ordinaryMark N X).symm).hom,
    (ofIso (A := ED) (X := ⟨V⟩) (Y := (Qs hs).obj ⟨X.obj⟩) (ordinaryMark N X).symm).isIso_hom⟩

private theorem stageMark_w {N : Lift P V} {X Y : Over P N.obj EA}
    (f : X ⟶ Y) :
    (stageMark hs N X).obj.hom ≫ (Qs hs).map f.val = (stageMark hs N Y).obj.hom := by
  obtain ⟨S, hS, w⟩ := f.property
  rw [← hS]
  change (ofIso (A := ED) (X := ⟨V⟩) (Y := (Qs hs).obj ⟨X.obj⟩)
    (ordinaryMark N X).symm).hom ≫ ofSpan (QuillenCategory.mapSpan hs S) = _
  apply (graph_comp_span_iff (ordinaryMark N X) (ordinaryMark N Y) _).2
  change (s P).map S.l ≫ (s P).map X.hom ≫ N.mark.hom =
    (s P).map S.r ≫ (s P).map Y.hom ≫ N.mark.hom
  simp only [← Functor.map_comp_assoc]
  exact congrArg (fun g => (s P).map g ≫ N.mark.hom) w

/-- The stage comparison sends a compatible span to its unchanged class. -/
private def stageFunctor (hs : EA.IsExactFunctor ED (s P))
    (N : Lift P V) : Over P N.obj EA ⥤ markedValue (Qs hs) V where
  obj := stageMark hs N
  map f := ⟨StructuredArrow.homMk f.val (stageMark_w f)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

private instance (N : Lift P V) : (stageFunctor hs N).Faithful where
  map_injective h := Subtype.ext (congrArg (fun f => f.hom.right) h)

private theorem ordinaryMark_postcompose {N K : Lift P V} (f : N ⟶ K)
    (X : Over P N.obj EA) :
    ordinaryMark K ((Specs.D04AllKernel.postcompose EA f.val (Lift.map_isIso f)).obj X) =
      ordinaryMark N X := by
  apply Iso.ext
  change (s P).map (X.hom ≫ f.val) ≫ K.mark.hom = (s P).map X.hom ≫ N.mark.hom
  rw [Functor.map_comp, Category.assoc]
  exact congrArg ((s P).map X.hom ≫ ·) f.property

private abbrev markedProjection (hs : EA.IsExactFunctor ED (s P)) :
    markedValue (Qs hs) V ⥤ QuillenCategory EA :=
  inclusionValue (Qs hs) V ⋙ StructuredArrow.proj _ _

private theorem stageFunctor_postcompose {N K : Lift P V} (f : N ⟶ K) :
    Specs.D04AllKernel.postcompose EA f.val (Lift.map_isIso f) ⋙ stageFunctor hs K =
      stageFunctor hs N := by
  let F := Specs.D04AllKernel.postcompose EA f.val (Lift.map_isIso f) ⋙ stageFunctor hs K
  let G := stageFunctor hs N
  have ho (X : Over P N.obj EA) : F.obj X = G.obj X := by
    apply ObjectProperty.FullSubcategory.ext
    refine StructuredArrow.obj_ext (F.obj X).obj (G.obj X).obj rfl ?_
    simp only [eqToHom_refl, CategoryTheory.Functor.map_id]
    change (ofIso (A := ED) (X := ⟨V⟩) (Y := ⟨(s P).obj X.obj⟩)
      (ordinaryMark K ((Specs.D04AllKernel.postcompose EA f.val (Lift.map_isIso f)).obj X)).symm).hom ≫ 𝟙 _ = (ofIso (ordinaryMark N X).symm).hom
    simp only [Category.comp_id]
    rw [ordinaryMark_postcompose]
  refine CategoryTheory.Functor.ext (F := F) (G := G) ho (h_map := ?_)
  intro X Y a
  apply (markedProjection hs).map_injective
  simp only [CategoryTheory.Functor.map_comp, eqToHom_map]
  let QX : QuillenCategory EA := ⟨X.obj⟩
  let QY : QuillenCategory EA := ⟨Y.obj⟩
  change (a.val : QX ⟶ QY) = eqToHom (_ : QX = QX) ≫ (a.val : QX ⟶ QY) ≫
    eqToHom (_ : QY = QY)
  simp

private def markingCocone (hs : EA.IsExactFunctor ED (s P)) :
    Cocone (liftDiagram (V := V) EA) where
  pt := Cat.of (markedValue (Qs hs) V)
  ι :=
    { app := fun N => (stageFunctor hs N).toCatHom
      naturality := fun N K f => by
        change (liftDiagram EA).map f ≫ (stageFunctor hs K).toCatHom =
          (stageFunctor hs N).toCatHom ≫ 𝟙 (Cat.of (markedValue (Qs hs) V))
        refine Eq.trans ?_ (Category.comp_id _).symm
        apply Cat.Hom.ext
        exact stageFunctor_postcompose f }

private theorem stageFunctor_canonical (N : Lift P V) :
    Specs.D04Transport.IsCanonicalStage (Qs hs) N (stageFunctor hs N) := by
  constructor
  · intro X
    exact ⟨rfl, HEq.rfl⟩
  · intros
    rfl

private theorem stageFunctor_obj_surj (Y : markedValue (Qs hs) V) :
    ∃ (N : Lift P V) (X : Over P N.obj EA), (stageFunctor hs N).obj X = Y := by
  obtain ⟨e, he, _⟩ := (QuillenCategory.isIso_iff_existsUnique Y.obj.hom).1 Y.property
  change V ≅ (s P).obj Y.obj.right.obj at e
  let N : Lift P V := ⟨Y.obj.right.obj, e.symm⟩
  let X : Over P N.obj EA := ⟨N.obj, 𝟙 _, by rw [CategoryTheory.Functor.map_id]; infer_instance⟩
  refine ⟨N, X, ?_⟩
  apply ObjectProperty.FullSubcategory.ext
  refine StructuredArrow.obj_ext ((stageFunctor hs N).obj X).obj Y.obj ?_ ?_
  · change (⟨Y.obj.right.obj⟩ : QuillenCategory EA) = Y.obj.right
    rfl
  · simp only [eqToHom_refl, CategoryTheory.Functor.map_id, Category.comp_id]
    have hm : (ordinaryMark N X).symm = e := by
      apply Iso.ext
      apply (cancel_mono (ordinaryMark N X).hom).1
      change (ordinaryMark N X).inv ≫ (ordinaryMark N X).hom =
        e.hom ≫ ((s P).map (𝟙 N.obj) ≫ e.inv)
      have hid := (s P).map_id N.obj
      rw [hid, Category.id_comp, Iso.hom_inv_id, Iso.inv_hom_id]
    exact (congrArg (fun e' => (ofIso e').hom) hm).trans he.symm

private def extendLift (N : Lift P V) {K : A} (g : N.obj ⟶ K)
    (hg : IsIso ((s P).map g)) : Lift P V :=
  ⟨K, (asIso ((s P).map g)).symm ≪≫ N.mark⟩

private def extendLiftHom (N : Lift P V) {K : A} (g : N.obj ⟶ K)
    (hg : IsIso ((s P).map g)) : N ⟶ extendLift N g hg :=
  ⟨g, by change (s P).map g ≫ inv ((s P).map g) ≫ N.mark.hom = _
         simp⟩

private theorem objectEqualityOfMarkEquality {N : Lift P V} {X Y : Over P N.obj EA}
    (eq : (stageFunctor hs N).obj X = (stageFunctor hs N).obj Y) :
    HEq ((s P).map X.hom) ((s P).map Y.hom) := by
  obtain ⟨x, p, hp⟩ := X
  obtain ⟨y, q, hq⟩ := Y
  have hxy := congrArg (fun t => t.obj.right.obj) eq
  change x = y at hxy
  subst y
  have mark_eq {U W : markedValue (Qs hs) V} (h : U = W) :
      HEq U.obj.hom W.obj.hom := by cases h; rfl
  have hw := eq_of_heq (mark_eq (U := (stageFunctor hs N).obj ⟨x, p, hp⟩)
    (W := (stageFunctor hs N).obj ⟨x, q, hq⟩) eq)
  have he := QuillenCategory.ofIso_hom_injective hw
  have h := congrArg (fun i => i.inv) he
  apply heq_of_eq
  apply (cancel_mono N.mark.hom).1
  exact h

private theorem stageFunctor_eventual_obj_eq {N : Lift P V}
    (X Y : Over P N.obj EA) (h : (stageFunctor hs N).obj X = (stageFunctor hs N).obj Y) :
    ∃ (K : Lift P V) (g : N ⟶ K),
      (Specs.D04AllKernel.postcompose EA g.val (Lift.map_isIso g)).obj X =
        (Specs.D04AllKernel.postcompose EA g.val (Lift.map_isIso g)).obj Y := by
  have he := objectEqualityOfMarkEquality h
  have hxy := congrArg (fun t => t.obj.right.obj) h
  obtain ⟨x, p, hp⟩ := X
  obtain ⟨y, q, hq⟩ := Y
  change x = y at hxy
  subst y
  have e : (s P).map p = (s P).map q := eq_of_heq he
  obtain ⟨K, g, hg, hcom⟩ := equalize p q e
  refine ⟨extendLift N g hg, extendLiftHom N g hg, ?_⟩
  simp only [Specs.D04AllKernel.postcompose, extendLiftHom, extendLift]
  congr

/-- A span at the marked vertex becomes compatible after killing its incidence difference. -/
private theorem stageFunctor_eventual_map_surj {N : Lift P V}
    (X Y : Over P N.obj EA) (f : (stageFunctor hs N).obj X ⟶ (stageFunctor hs N).obj Y) :
    ∃ (K : Lift P V) (g : N ⟶ K)
      (a : (Specs.D04AllKernel.postcompose EA g.val (Lift.map_isIso g)).obj X ⟶
        (Specs.D04AllKernel.postcompose EA g.val (Lift.map_isIso g)).obj Y),
      (stageFunctor hs K).map a ≍ f := by
  obtain ⟨S, hS⟩ := QuillenCategory.exists_span f.hom.right
  have hw := StructuredArrow.w f.hom
  rw [← hS] at hw
  change (ofIso (ordinaryMark N X).symm).hom ≫ ofSpan (QuillenCategory.mapSpan hs S) =
    (ofIso (ordinaryMark N Y).symm).hom at hw
  have h := (graph_comp_span_iff (ordinaryMark N X) (ordinaryMark N Y) _).1 hw
  have hcomp : (s P).map (S.l ≫ X.hom) = (s P).map (S.r ≫ Y.hom) := by
    apply (cancel_mono N.mark.hom).1
    change (s P).map S.l ≫ (s P).map X.hom ≫ N.mark.hom =
      (s P).map S.r ≫ (s P).map Y.hom ≫ N.mark.hom at h
    simpa only [CategoryTheory.Functor.map_comp, Category.assoc] using h
  obtain ⟨K, g, hg, he⟩ := equalize _ _ hcomp
  let K' := extendLift N g hg
  let g' := extendLiftHom N g hg
  let T := Specs.D04AllKernel.postcompose EA g'.val (Lift.map_isIso g')
  have w : Specs.D04EpiKernel.Compatible (X := T.obj X) (Y := T.obj Y) S := by
    change S.l ≫ (X.hom ≫ g) = S.r ≫ (Y.hom ≫ g)
    simpa only [Category.assoc] using he
  let a : T.obj X ⟶ T.obj Y := SerreEpicKernelComparison.ofCompatibleSpan S w
  refine ⟨K', g', a, ?_⟩
  have eo (Z : Over P N.obj EA) : (stageFunctor hs K').obj (T.obj Z) =
      (stageFunctor hs N).obj Z := CategoryTheory.Functor.congr_obj (stageFunctor_postcompose g') Z
  have hx := eo X
  have hy := eo Y
  apply (conj_eqToHom_iff_heq _ _ hx hy).1
  apply (markedProjection hs).map_injective
  simp only [CategoryTheory.Functor.map_comp, eqToHom_map]
  let QX : QuillenCategory EA := ⟨X.obj⟩
  let QY : QuillenCategory EA := ⟨Y.obj⟩
  change (ofSpan S : QX ⟶ QY) = eqToHom (_ : QX = QX) ≫
    (f.hom.right : QX ⟶ QY) ≫ eqToHom (_ : QY = QY)
  simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using hS

private abbrev transition (E : ExactStructure A) {N K : Lift P V} (g : N ⟶ K) :
    Over P N.obj E ⥤ Over P K.obj E :=
  Specs.D04AllKernel.postcompose E g.val (Lift.map_isIso g)

private theorem transition_comp {N K L : Lift P V} (g : N ⟶ K) (t : K ⟶ L) :
    transition EA (g ≫ t) = transition EA g ⋙ transition EA t :=
  congrArg Cat.Hom.toFunctor ((liftDiagram EA).map_comp g t)

private theorem cast_map_heq {C D : Type u} [SmallCategory C] [SmallCategory D] (F : C ⥤ D)
    {X X' Y Y' : C} (hx : X = X') (hy : Y = Y') (a : X' ⟶ Y') :
    F.map (eqToHom hx ≫ a ≫ eqToHom hy.symm) ≍ F.map a := by
  cases hx
  cases hy
  simp

private theorem map_heq_of_functor_eq {C D : Type u} [SmallCategory C] [SmallCategory D]
    {F G : C ⥤ D} (h : F = G) {X Y : C} (a : X ⟶ Y) : F.map a ≍ G.map a := by
  cases h
  rfl

private theorem map_eq_of_faithful {C D : Type u} [SmallCategory C] [SmallCategory D]
    (F : C ⥤ D) [F.Faithful] {n : ℕ} {x y : ComposableArrows C n}
    (ho : ∀ i, x.obj i = y.obj i) (h : x ⋙ F = y ⋙ F) : x = y := by
  refine ComposableArrows.ext ho ?_
  intro i hi
  apply F.map_injective
  simp only [CategoryTheory.Functor.map_comp, eqToHom_map]
  have hh := CategoryTheory.Functor.congr_hom h
    (homOfLE (show (⟨i, by omega⟩ : Fin (n + 1)) ≤ ⟨i + 1, by omega⟩ from Nat.le_succ _))
  exact hh

/-- All vertices of a chain in the marked category can be put at a common lift. -/
private theorem verticesAtStage {I : Type*} [Finite I] (Y : I → markedValue (Qs hs) V) :
    ∃ (N : Lift P V) (X : I → Over P N.obj EA), ∀ i, (stageFunctor hs N).obj (X i) = Y i := by
  classical
  let := Fintype.ofFinite I
  choose N X hX using fun i => stageFunctor_obj_surj (Y i)
  obtain ⟨K, hl⟩ := IsFiltered.sup_objs_exists (Finset.univ.image N)
  have H (i : I) : Nonempty (N i ⟶ K) := hl (Finset.mem_image_of_mem N (Finset.mem_univ i))
  let g (i : I) := Classical.choice (H i)
  refine ⟨K, fun i => (transition EA (g i)).obj (X i), fun i => ?_⟩
  exact (CategoryTheory.Functor.congr_obj (stageFunctor_postcompose (g i)) (X i)).trans (hX i)

private theorem chainAtStage {n : ℕ} (p : ComposableArrows (markedValue (Qs hs) V) n) :
    ∃ (N : Lift P V) (q : ComposableArrows (Over P N.obj EA) n), q ⋙ stageFunctor hs N = p := by
  obtain ⟨N, X, hX⟩ := verticesAtStage (hs := hs) p.obj
  let e (i : Fin n) : p.obj i.castSucc ⟶ p.obj i.succ :=
    p.map (homOfLE (Fin.castSucc_le_succ i))
  let f (i : Fin n) : (stageFunctor hs N).obj (X i.castSucc) ⟶
      (stageFunctor hs N).obj (X i.succ) :=
    eqToHom (hX i.castSucc) ≫ e i ≫ eqToHom (hX i.succ).symm
  choose K g a ha using fun i => stageFunctor_eventual_map_surj _ _ (f i)
  obtain ⟨L, t, j, hj⟩ := IsFiltered.wideSpan g
  let U (i : Fin (n + 1)) := (transition EA t).obj (X i)
  have hu (i : Fin n) (k : Fin (n + 1)) : U k =
      (transition EA (j i)).obj ((transition EA (g i)).obj (X k)) := by
    change (transition EA t).obj (X k) = _
    rw [← hj i, transition_comp]
    rfl
  let b (i : Fin n) : U i.castSucc ⟶ U i.succ :=
    eqToHom (hu i i.castSucc) ≫ (transition EA (j i)).map (a i) ≫
      eqToHom (hu i i.succ).symm
  have hb (i : Fin n) : (stageFunctor hs L).map (b i) ≍ e i := by
    refine (cast_map_heq (stageFunctor hs L) (hu i i.castSucc) (hu i i.succ)
      ((transition EA (j i)).map (a i))).trans ?_
    refine (map_heq_of_functor_eq (stageFunctor_postcompose (j i)) (a i)).trans ?_
    exact (ha i).trans ((conj_eqToHom_iff_heq _ _ (hX i.castSucc) (hX i.succ)).1 rfl)
  let q := ComposableArrows.mkOfObjOfMapSucc U b
  have hq (i : Fin (n + 1)) : (q ⋙ stageFunctor hs L).obj i = p.obj i :=
    (CategoryTheory.Functor.congr_obj (stageFunctor_postcompose t) (X i)).trans (hX i)
  refine ⟨L, q, ComposableArrows.ext hq (fun k hk => ?_)⟩
  apply (conj_eqToHom_iff_heq _ _ (hq _) (hq _)).2
  let i : Fin n := ⟨k, hk⟩
  have eq := ComposableArrows.mkOfObjOfMapSucc_map_succ U b k hk
  change (stageFunctor hs L).map (q.map' k (k+1)) ≍ e i
  rw [eq]
  exact hb i

private theorem chainsEventuallyEqual {n : ℕ} (N : Lift P V)
    (x y : ComposableArrows (Over P N.obj EA) n) (h : x ⋙ stageFunctor hs N = y ⋙ stageFunctor hs N) :
    ∃ (K : Lift P V) (g : N ⟶ K), x ⋙ transition EA g = y ⋙ transition EA g := by
  have ho (i : Fin (n + 1)) : (stageFunctor hs N).obj (x.obj i) = (stageFunctor hs N).obj (y.obj i) :=
    CategoryTheory.Functor.congr_obj h i
  choose K g hg using fun i => stageFunctor_eventual_obj_eq (x.obj i) (y.obj i) (ho i)
  obtain ⟨L, t, j, hj⟩ := IsFiltered.wideSpan g
  refine ⟨L, t, map_eq_of_faithful (stageFunctor hs L) ?_ ?_⟩
  · intro i
    change (transition EA t).obj (x.obj i) = (transition EA t).obj (y.obj i)
    rw [← hj i, transition_comp]
    exact congrArg (transition EA (j i)).obj (hg i)
  · change x ⋙ (transition EA t ⋙ stageFunctor hs L) =
      y ⋙ (transition EA t ⋙ stageFunctor hs L)
    rw [stageFunctor_postcompose t]
    exact h

private def markingCoconeIsColimit (hs : EA.IsExactFunctor ED (s P)) :
    IsColimit (markingCocone (V := V) hs) := by
  apply isColimitOfReflects nerveFunctor
  apply evaluationJointlyReflectsColimits
  intro d
  obtain ⟨d⟩ := d
  induction d using SimplexCategory.rec with | _ n
  apply Types.FilteredColimit.isColimitOf'
  · intro p
    obtain ⟨N, q, hq⟩ := chainAtStage (hs := hs) (n := n) p
    exact ⟨N, q, hq.symm⟩
  · intro N x y h
    exact chainsEventuallyEqual (hs := hs) (n := n) N x y h

end Stage


theorem filteredColimit : Specs.D04Transport.FilteredColimit.{u} := by
  intro A _ _ P _ EA ED _ _ hs Q hQ V
  have h := induced_eq_map hQ
  subst Q
  exact ⟨liftsFiltered, (markingCocone hs).ι, stageFunctor_canonical, ⟨markingCoconeIsColimit hs⟩⟩

open private weak_comp weak_cancel_left weak_cancel_right weakEquivalence_of_homotopyInverse
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.BisimplicialRealization
open private weak_of_homotopic from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.QuillenA
open private standardMono standardEpi kernelAlong kernelAlong_ι kernelAlong_pullback kernelMap
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Localization.SerreEpicKernelComparison
open private compareZero zeroMark compareZero_full compareZero_faithful compareZero_essSurj
  exact_of_preserves from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Localization.MarkedQuotientObjects
open private comp_isoSpan exact_comp from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.QuillenCategory

section Zero

variable {EA : ExactStructure A} {ED : ExactStructure (SerreQuotient.Quotient P)}
variable {hs : EA.IsExactFunctor ED (s P)}

private abbrev Weak {C D : Type u} [SmallCategory C] [SmallCategory D] (F : C ⥤ D) : Prop :=
  IsWeakEquivalence (classifyingSpace.map F.toCatHom).hom

private theorem stageWeak (hA : Usual EA) (N : Lift P V) :
    Weak (stageFunctor hs N) :=
  FilteredNerves.classifyingStagesWeak (markingCoconeIsColimit hs)
    (fun f => SerreKernelComparison.postcomposition P EA hA f.val (Lift.map_isIso f)) N

private def graphMono {D : Type u} [SmallCategory D] [Abelian D]
    {E : ExactStructure D} (hE : Usual E) {X Y : D} (i : X ⟶ Y) [Mono i] :
    QuillenCategory.Span E X Y :=
  ⟨X, 𝟙 _, i, E.admissibleEpi_id _, standardMono hE i⟩

private theorem zeroInclusion_comp_iso
    {D : Type u} [SmallCategory D] [Abelian D]
    {E : ExactStructure D} (hE : Usual E) {X Y : D} (e : X ≅ Y) :
    Specs.D04Transport.zeroInclusion hE X ≫ (ofIso (A := E) (X := ⟨X⟩) (Y := ⟨Y⟩) e).hom =
      Specs.D04Transport.zeroInclusion hE Y := by
  change ofSpan _ ≫ ofSpan (isoSpan e) = ofSpan _
  rw [comp_isoSpan]
  apply ofSpan_eq_iff.mpr
  exact ⟨Iso.refl _, (isZero_zero D).eq_of_src _ _, (isZero_zero D).eq_of_src _ _⟩

attribute [local instance] Specs.D04EpiKernel.serreFiniteProducts

variable {B : ExactStructure P.FullSubcategory}
variable {hi : B.IsExactFunctor EA (SerreQuotient.inclusion P)}

private abbrev kernelToZero (N : Lift P V) (hB : Usual B) :=
  SerreEpicKernelComparison.kernelFunctor P N.obj EA hB ⋙
    compareZero hs hi ⋙ inclusionValue (Qs hs) 0

private abbrev stageToZero (N : Lift P V) (hD : Usual ED) :=
  stageFunctor hs N ⋙ inclusionValue (Qs hs) V ⋙ Specs.D04Transport.toZero (Qs hs) hD V

private theorem kernelSpan_w (N : Lift P V) (hA : Usual EA) (hD : Usual ED)
    (hB : Usual B) (X : Over P N.obj EA) :
    ((kernelToZero (hs := hs) (hi := hi) N hB).obj X).hom ≫
      (Qs hs).map (ofSpan (X := ⟨kernel X.hom⟩) (Y := ⟨X.obj⟩) (graphMono hA (kernel.ι X.hom))) =
        ((stageToZero (hs := hs) N hD).obj X).hom := by
  change (zeroMark (hs := hs) (hi := hi) (⟨Specs.D04EpiKernel.kernelObject X⟩ :
    QuillenCategory B)).hom ≫ ofSpan (QuillenCategory.mapSpan hs (graphMono hA (kernel.ι X.hom))) =
    Specs.D04Transport.zeroInclusion hD _ ≫ (ofIso (ordinaryMark N X).symm).hom
  rw [zeroInclusion_comp_iso]
  let z := ((isZero_zero (SerreQuotient.Quotient P)).iso
    ((SerreQuotient.isZero_obj_iff P _).2 (Specs.D04EpiKernel.kernelObject X).property))
  change ofSpan (isoSpan z) ≫ _ = ofSpan _
  rw [isoSpan_comp]
  apply ofSpan_eq_iff.mpr
  have hz := (isZero_zero (SerreQuotient.Quotient P)).of_iso z.symm
  exact ⟨z.symm, hz.eq_of_src _ _, hz.eq_of_src _ _⟩

/-- The inclusion of the actual kernel compares the two functors into the zero comma category. -/
private def kernelToStage (N : Lift P V) (hA : Usual EA) (hD : Usual ED) (hB : Usual B) :
    kernelToZero (hs := hs) (hi := hi) N hB ⟶ stageToZero (hs := hs) N hD where
  app X := StructuredArrow.homMk
    (ofSpan (X := ⟨kernel X.hom⟩) (Y := ⟨X.obj⟩) (graphMono hA (kernel.ι X.hom)))
    (kernelSpan_w N hA hD hB X)
  naturality {X Y} f := by
    apply StructuredArrow.hom_ext
    obtain ⟨S, hw, rfl⟩ := SerreEpicKernelComparison.exists_compatibleSpan f
    let T := SerreEpicKernelComparison.restrictSpan hB S hw
    let T' := QuillenCategory.mapSpan hi T
    let KX : QuillenCategory EA := ⟨kernel X.hom⟩
    let KY : QuillenCategory EA := ⟨kernel Y.hom⟩
    let MX : QuillenCategory EA := ⟨X.obj⟩
    let MY : QuillenCategory EA := ⟨Y.obj⟩
    let GX : QuillenCategory.Span EA KX.obj MX.obj := graphMono hA (kernel.ι X.hom)
    let GY : QuillenCategory.Span EA KY.obj MY.obj := graphMono hA (kernel.ι Y.hom)
    change (QuillenCategory.map hi).map (X := ⟨Specs.D04EpiKernel.kernelObject X⟩)
      (Y := ⟨Specs.D04EpiKernel.kernelObject Y⟩)
      (kernelMap hB (SerreEpicKernelComparison.ofCompatibleSpan S hw)) ≫
      ofSpan (X := KY) (Y := MY) GY =
      ofSpan (X := KX) (Y := MX) GX ≫ ofSpan (X := MX) (Y := MY) S
    rw [SerreEpicKernelComparison.kernelMap_ofCompatibleSpan]
    change ofSpan T' ≫ ofSpan (X := KY) (Y := MY) GY =
      ofSpan (X := KX) (Y := MX) GX ≫ ofSpan (X := MX) (Y := MY) S
    rw [QuillenCategory.comp_of_pullback T' GY
      (IsPullback.of_id_fst (f := T'.r))]
    have sq : IsPullback _ _ GX.r S.l := (kernelAlong_pullback (b := X.hom) S.l rfl).flip
    refine Eq.trans ?_
      (QuillenCategory.comp_of_pullback (X := KX) (Y := MX) (Z := MY) GX S sq).symm
    obtain ⟨e, hl, hr⟩ := SerreEpicKernelComparison.restrictSpan_restricts hB S hw
    refine ofSpan_eq_iff.mpr ⟨e, ?_, ?_⟩
    · change e.hom ≫ (kernelAlong (b := X.hom) S.l rfl ≫ 𝟙 _) = 𝟙 _ ≫ T.l.hom
      simp only [Category.comp_id, Category.id_comp]
      apply (cancel_mono (kernel.ι X.hom)).1
      rw [Category.assoc, kernelAlong_ι]
      exact hl.symm
    · exact hr.symm

private theorem zeroTransport_canonical
    (hA : Usual EA) (hD : Usual ED) (V : SerreQuotient.Quotient P) :
    Weak (Specs.D04Transport.toZero (Qs hs) hD V) := by
  let B := ExactStructure.abelianExactStructure P.FullSubcategory
  have hB : Usual B := fun _ => Iff.rfl
  have hlim := SerreQuotient.inclusion_exact P
  let := hlim.1
  let := hlim.2
  let hi : B.IsExactFunctor EA (SerreQuotient.inclusion P) := exact_of_preserves hB hA _
  let := SerreQuotient.essSurj P
  let N : Lift P V := ⟨(s P).objPreimage V, (s P).objObjPreimageIso V⟩
  have hk : Weak (SerreEpicKernelComparison.kernelFunctor P N.obj EA hB) :=
    SerreKernelComparison.kernelComparison P N.obj EA B hA hB _
      (SerreEpicKernelComparison.kernelFunctor_action P N.obj EA hB)
  let : (compareZero hs hi).IsEquivalence :=
    ⟨compareZero_faithful hs hi, compareZero_full hs hi hB, compareZero_essSurj hs hi⟩
  have hZ : Weak (compareZero hs hi) := by
    have he := Topology.classifyingEquivalence (compareZero hs hi).asEquivalence
    exact weakEquivalence_of_homotopyInverse _ he
  have incl (W : SerreQuotient.Quotient P) : Weak (inclusionValue (Qs hs) W) :=
    MarkedQuotientObjects.inclusionWeakEquivalence P hA hD (QuillenCategory.induced_map hs) W
  have hroute : Weak (kernelToZero (hs := hs) (hi := hi) N hB) :=
    weak_comp hk (weak_comp hZ (incl 0))
  have htop : Weak (stageToZero (hs := hs) N hD) :=
    weak_of_homotopic (Topology.classifyingNatTrans (kernelToStage (hs := hs) (hi := hi)
      N hA hD hB)) hroute
  exact weak_cancel_left (weak_comp (stageWeak hA N) (incl V)) htop

end Zero

theorem zeroTransport : Specs.D04Transport.ZeroTransport.{u} := by
  intro A _ _ P _ EA ED hA hD hs Q hQ V
  have h := induced_eq_map hQ
  subst Q
  exact zeroTransport_canonical hA hD V


section Transport

private theorem weakEquivalenceOfEquivalence {C D : Type u} [SmallCategory C] [SmallCategory D]
    (e : C ≌ D) : Weak e.functor :=
  weakEquivalence_of_homotopyInverse _ (Topology.classifyingEquivalence e)

private theorem weakOfNatIso {C D : Type u} [SmallCategory C] [SmallCategory D]
    {F G : C ⥤ D} (e : F ≅ G) (h : Weak F) : Weak G :=
  weak_of_homotopic (Topology.classifyingNatTrans e.hom) h

private def precomposeCompIso {C D : Type u} [SmallCategory C] [SmallCategory D]
    (F : C ⥤ D) {X Y Z : D} (f : X ⟶ Y) (g : Y ⟶ Z) :
    StructuredArrow.map (T := F) (f ≫ g) ≅ StructuredArrow.map g ⋙ StructuredArrow.map f :=
  NatIso.ofComponents (fun x => StructuredArrow.isoMk (Iso.refl _) (by
    change ((f ≫ g) ≫ x.hom) ≫ F.map (𝟙 _) = f ≫ g ≫ x.hom
    simp [Category.assoc]))
    (fun {a b} t => StructuredArrow.hom_ext _ _ (by simp))

private theorem zeroInclusion_comp_graphMono
    {D : Type u} [SmallCategory D] [Abelian D]
    {E : ExactStructure D} (hE : Usual E) {X Y : D} (m : X ⟶ Y) [Mono m] :
    Specs.D04Transport.zeroInclusion hE X ≫
      ofSpan (X := ⟨X⟩) (Y := ⟨Y⟩) (graphMono hE m) =
        Specs.D04Transport.zeroInclusion hE Y := by
  let S : QuillenCategory.Span E (0 : D) X :=
    ⟨0, 𝟙 _, 0, E.admissibleEpi_id _, by
      have : Mono (0 : (0 : D) ⟶ X) := (isZero_zero D).mono _
      exact standardMono hE _⟩
  let T := graphMono hE m
  change ofSpan (X := ⟨(0 : D)⟩) (Y := ⟨X⟩) S ≫ ofSpan (Y := ⟨Y⟩) T = ofSpan _
  have sq : IsPullback (𝟙 S.apex) S.r S.r T.l := IsPullback.of_id_fst
  rw [QuillenCategory.comp_of_pullback S T sq]
  apply ofSpan_eq_iff.mpr
  exact ⟨Iso.refl _, (isZero_zero D).eq_of_src _ _, (isZero_zero D).eq_of_src _ _⟩

private theorem transportOfMono {A D : Type u} [SmallCategory A] [Abelian A]
    [SmallCategory D] [Abelian D] {EA : ExactStructure A} {ED : ExactStructure D}
    (F : QuillenCategory EA ⥤ QuillenCategory ED) (hD : Usual ED)
    (hzero : ∀ V : D, Weak (StructuredArrow.map (T := F) (Specs.D04Transport.zeroInclusion hD V)))
    {X Y : D} (m : X ⟶ Y) [Mono m] :
    Weak (StructuredArrow.map (T := F) (ofSpan (X := ⟨X⟩) (Y := ⟨Y⟩) (graphMono hD m))) := by
  let a : (⟨X⟩ : QuillenCategory ED) ⟶ ⟨Y⟩ := ofSpan (graphMono hD m)
  let b := Specs.D04Transport.zeroInclusion hD X
  have hba : b ≫ a = Specs.D04Transport.zeroInclusion hD Y := zeroInclusion_comp_graphMono hD m
  have h := weakOfNatIso (precomposeCompIso F b a) (hba.symm ▸ hzero Y)
  exact weak_cancel_right (hzero X) h

/-- Every Quillen span is a reversed epimorphism followed by a monomorphism. -/
private theorem span_factorization {D : Type u} [SmallCategory D] [Abelian D]
    {E : ExactStructure D} (hE : Usual E) {X Y : QuillenCategory E}
    (S : QuillenCategory.Span E X.obj Y.obj) [Mono S.r] :
    ofSpan S = ofSpan (X := X) (Y := ⟨S.apex⟩) (QuillenCategory.epiSpan S.wl) ≫
      ofSpan (Y := Y) (graphMono hE S.r) := by
  let T := QuillenCategory.epiSpan S.wl
  let U := graphMono hE S.r
  change ofSpan S = ofSpan (Y := ⟨S.apex⟩) T ≫ ofSpan U
  have sq : IsPullback (𝟙 S.apex) (𝟙 S.apex) T.r U.l := IsPullback.of_id_fst
  rw [QuillenCategory.comp_of_pullback (X := X) (Y := ⟨S.apex⟩) (Z := Y) T U sq]
  apply ofSpan_eq_iff.mpr
  exact ⟨Iso.refl _, by simp [QuillenCategory.spanOfPullback, T, QuillenCategory.epiSpan],
    by simp [QuillenCategory.spanOfPullback, U, graphMono]⟩

end Transport


section OppositeQuillen

open Opposite
open private isPullback_of_pushout_of_mono isPushout_of_pullback_of_epi
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Localization.SerreEpicKernelComparison

/-- The two pushouts of adjacent spans compose to the pushout of their pullback composite. -/
private theorem compositePushout {D : Type u} [SmallCategory D] [Abelian D]
    {R S T X Y Z U V W : D}
    {a : R ⟶ S} {b : R ⟶ T} {p : S ⟶ X} {i : S ⟶ Y} {q : T ⟶ Y} {j : T ⟶ Z}
    {x : X ⟶ U} {y : Y ⟶ U} {y' : Y ⟶ V} {z : Z ⟶ V}
    {d : U ⟶ W} {e : V ⟶ W}
    (pb : IsPullback a b i q) (s : IsPushout p i x y) (t : IsPushout q j y' z)
    (w : IsPushout y y' d e) [Epi q] :
    IsPushout (a ≫ p) (b ≫ j) (x ≫ d) (z ≫ e) := by
  have hy : q ≫ y ≫ d = j ≫ z ≫ e := by rw [w.w, ← Category.assoc, t.w, Category.assoc]
  refine IsPushout.mk' (by
    simp only [Category.assoc, s.w_assoc, ← Category.assoc a i, pb.w, Category.assoc, hy])
    (fun D f g hl hr => ?_) (fun D f g h => ?_)
  · have hmid : y ≫ d ≫ f = y ≫ d ≫ g := by
      apply (cancel_epi q).1
      simp only [← Category.assoc, hy]
      simpa only [Category.assoc] using congrArg (j ≫ ·) hr
    exact w.hom_ext (s.hom_ext (by simpa [Category.assoc] using hl) hmid)
      (t.hom_ext (by simpa only [← Category.assoc, ← w.w] using hmid)
        (by simpa [Category.assoc] using hr))
  · have hz : kernel.ι q ≫ j ≫ g = 0 := by
      let k := pb.lift (0 : kernel q ⟶ S) (kernel.ι q) (by simp)
      have hk : k ≫ (a ≫ p) ≫ f = k ≫ (b ≫ j) ≫ g := congrArg (k ≫ ·) h
      simp only [← Category.assoc] at hk
      rw [pb.lift_fst, pb.lift_snd] at hk
      simpa only [Category.assoc, zero_comp] using hk.symm
    let m := Abelian.epiDesc q (j ≫ g) hz
    have hm : q ≫ m = j ≫ g := Abelian.comp_epiDesc _ _ _
    have hp : p ≫ f = i ≫ m := by
      have : Epi a := Abelian.epi_fst_of_isLimit i q pb.isLimit
      apply (cancel_epi a).1
      rwa [← Category.assoc a i, pb.w, Category.assoc, hm, ← Category.assoc, ← Category.assoc]
    let l := s.desc f m hp
    let r := t.desc m g hm
    have hc : y ≫ l = y' ≫ r := (s.inr_desc _ _ _).trans (t.inl_desc _ _ _).symm
    refine ⟨w.desc l r hc, ?_, ?_⟩
    · rw [Category.assoc, w.inl_desc, s.inl_desc]
    · rw [Category.assoc, w.inr_desc, t.inr_desc]

variable {D : Type u} [SmallCategory D] [Abelian D]
variable {E : ExactStructure D} {EO : ExactStructure Dᵒᵖ}

private def dualSpanOfPushout (hO : Usual EO) {X Y : D} (S : QuillenCategory.Span E X Y)
    {U : D} {x : X ⟶ U} {y : Y ⟶ U} (sq : IsPushout S.l S.r x y) :
    QuillenCategory.Span EO (op X) (op Y) := by
  have : Mono S.r := E.mono_of_admissibleMono S.wr
  have : Epi S.l := E.epi_of_admissibleEpi S.wl
  have : Mono x := Abelian.mono_inl_of_isColimit _ _ sq.isColimit
  have : Epi y := sq.epi_inr_of_epi
  exact ⟨op U, x.op, y.op, standardEpi hO x.op, standardMono hO y.op⟩

private def dualSpan (hO : Usual EO) {X Y : D} (S : QuillenCategory.Span E X Y) :
    QuillenCategory.Span EO (op X) (op Y) :=
  dualSpanOfPushout hO S (IsPushout.of_hasPushout S.l S.r)

private theorem dualSpan_eq_of_pushouts (hO : Usual EO) {X Y : QuillenCategory E}
    (S : QuillenCategory.Span E X.obj Y.obj)
    {U V : D} {x₁ : X.obj ⟶ U} {y₁ : Y.obj ⟶ U} {x₂ : X.obj ⟶ V} {y₂ : Y.obj ⟶ V}
    (h₁ : IsPushout S.l S.r x₁ y₁) (h₂ : IsPushout S.l S.r x₂ y₂) :
    ofSpan (X := ⟨op X.obj⟩) (Y := ⟨op Y.obj⟩) (dualSpanOfPushout hO S h₁) =
      ofSpan (dualSpanOfPushout hO S h₂) := by
  let e := h₁.isoIsPushout _ _ h₂
  refine ofSpan_eq_iff.mpr ⟨e.symm.op, ?_, ?_⟩
  · apply Quiver.Hom.unop_inj
    exact IsPushout.inl_isoIsPushout_inv _ _ h₁ h₂
  · apply Quiver.Hom.unop_inj
    exact IsPushout.inr_isoIsPushout_inv _ _ h₁ h₂

private theorem dualSpan_congr (hO : Usual EO) {X Y : QuillenCategory E}
    {S T : QuillenCategory.Span E X.obj Y.obj} (e : S.apex ≅ T.apex)
    (hl : e.hom ≫ T.l = S.l) (hr : e.hom ≫ T.r = S.r) :
    ofSpan (X := ⟨op X.obj⟩) (Y := ⟨op Y.obj⟩) (dualSpan hO S) =
      ofSpan (dualSpan hO T) := by
  have hS := IsPushout.of_hasPushout S.l S.r
  have hT := IsPushout.of_hasPushout T.l T.r
  have hT' : IsPushout S.l S.r (pushout.inl T.l T.r) (pushout.inr T.l T.r) :=
    hT.of_iso' e (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simpa using hl) (by simpa using hr) (by simp) (by simp)
  exact dualSpan_eq_of_pushouts hO S hS hT'

private theorem dualSpan_comp (hO : Usual EO) {X Y Z : QuillenCategory E}
    (S : QuillenCategory.Span E X.obj Y.obj) (T : QuillenCategory.Span E Y.obj Z.obj) :
    ofSpan (X := ⟨op X.obj⟩) (Y := ⟨op Z.obj⟩) (dualSpan hO (Specs.C03.compSpan E S T)) =
      ofSpan (Y := ⟨op Y.obj⟩) (dualSpan hO S) ≫ ofSpan (dualSpan hO T) := by
  let s := IsPushout.of_hasPushout S.l S.r
  let t := IsPushout.of_hasPushout T.l T.r
  let w := IsPushout.of_hasPushout (pushout.inr S.l S.r) (pushout.inl T.l T.r)
  let pb := IsPullback.of_hasPullback S.r T.l
  have : Epi T.l := E.epi_of_admissibleEpi T.wl
  let C := Specs.C03.compSpan E S T
  have hx : IsPushout C.l C.r
      (pushout.inl S.l S.r ≫ pushout.inl (pushout.inr S.l S.r) (pushout.inl T.l T.r))
      (pushout.inr T.l T.r ≫ pushout.inr (pushout.inr S.l S.r) (pushout.inl T.l T.r)) :=
    compositePushout pb s t w
  have ex : IsPullback _ _ (dualSpan hO S).r (dualSpan hO T).l := w.op.flip
  refine Eq.trans (dualSpan_eq_of_pushouts hO C (IsPushout.of_hasPushout C.l C.r) hx) ?_
  refine Eq.trans ?_ (QuillenCategory.comp_of_pullback (X := ⟨op X.obj⟩) (Y := ⟨op Y.obj⟩)
    (Z := ⟨op Z.obj⟩) (dualSpan hO S) (dualSpan hO T) ex).symm
  apply ofSpan_eq_iff.mpr
  exact ⟨Iso.refl _, by rw [Iso.refl_hom, Category.id_comp]; rfl,
    by rw [Iso.refl_hom, Category.id_comp]; rfl⟩

private def dualQuillen (hO : Usual EO) : QuillenCategory E ⥤ QuillenCategory EO where
  obj X := ⟨op X.obj⟩
  map {X Y} := Quotient.lift (fun S => ofSpan (dualSpan hO S))
    (fun S T h => by
      have e := ofSpan_eq_iff.mp (Quotient.sound h : ofSpan S = ofSpan T)
      obtain ⟨e, hl, hr⟩ := e
      exact dualSpan_congr hO e hl hr)
  map_id X := by
    let S : QuillenCategory.Span E X.obj X.obj := CategoryTheory.Span.id X.obj
    let sq : IsPushout S.l S.r (𝟙 X.obj) (𝟙 X.obj) := IsPushout.of_id_fst (f := 𝟙 X.obj)
    change ofSpan (dualSpan hO S) = 𝟙 _
    refine Eq.trans (dualSpan_eq_of_pushouts hO S (IsPushout.of_hasPushout S.l S.r) sq) ?_
    rfl
  map_comp {X Y Z} f g := by
    obtain ⟨S, rfl⟩ := QuillenCategory.exists_span f
    obtain ⟨T, rfl⟩ := QuillenCategory.exists_span g
    exact dualSpan_comp hO S T


private instance dualQuillen_faithful (hO : Usual EO) :
    (dualQuillen (E := E) hO).Faithful where
  map_injective {X Y} {f g} h := by
    obtain ⟨S, rfl⟩ := QuillenCategory.exists_span f
    obtain ⟨T, rfl⟩ := QuillenCategory.exists_span g
    change ofSpan (X := ⟨op X.obj⟩) (Y := ⟨op Y.obj⟩) (dualSpan hO S) =
      ofSpan (dualSpan hO T) at h
    obtain ⟨e, hl, hr⟩ := ofSpan_eq_iff.mp h
    have hl' := congrArg Quiver.Hom.unop hl
    have hr' := congrArg Quiver.Hom.unop hr
    have hs : Mono S.r := E.mono_of_admissibleMono S.wr
    have ht : Mono T.r := E.mono_of_admissibleMono T.wr
    have s := (isPullback_of_pushout_of_mono (IsPushout.of_hasPushout S.l S.r).flip).flip
    have t := (isPullback_of_pushout_of_mono (IsPushout.of_hasPushout T.l T.r).flip).flip
    have t' : IsPullback T.l T.r (pushout.inl S.l S.r) (pushout.inr S.l S.r) :=
      t.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) e.unop
        (by simp) (by simp)
        (by rw [Iso.refl_hom, Category.id_comp]; exact hl')
        (by rw [Iso.refl_hom, Category.id_comp]; exact hr')
    refine ofSpan_eq_iff.mpr ⟨s.isoIsPullback X.obj Y.obj t', ?_, ?_⟩
    · exact s.isoIsPullback_hom_fst X.obj Y.obj t'
    · exact s.isoIsPullback_hom_snd X.obj Y.obj t'

private theorem dualQuillen_full (hA : Usual E) (hO : Usual EO) :
    (dualQuillen (E := E) hO).Full where
  map_surjective {X Y} f := by
    obtain ⟨S, rfl⟩ := QuillenCategory.exists_span f
    let l : X.obj ⟶ S.apex.unop := S.l.unop
    let r : Y.obj ⟶ S.apex.unop := S.r.unop
    have : Epi S.l := EO.epi_of_admissibleEpi S.wl
    have : Mono S.r := EO.mono_of_admissibleMono S.wr
    have : Mono l := inferInstanceAs (Mono S.l.unop)
    have : Epi r := inferInstanceAs (Epi S.r.unop)
    have pb := IsPullback.of_hasPullback l r
    have : Epi (pullback.fst l r) := Abelian.epi_pullback_of_epi_g l r
    have : Mono (pullback.snd l r) := pb.mono_snd_of_mono
    have : Epi (biprod.desc l (-r)) := epi_of_epi_fac (biprod.inr_desc l (-r))
    have po := isPushout_of_pullback_of_epi pb
    let T : QuillenCategory.Span E X.obj Y.obj :=
      ⟨pullback l r, pullback.fst l r, pullback.snd l r, standardEpi hA _, standardMono hA _⟩
    refine ⟨ofSpan T, ?_⟩
    change ofSpan (dualSpan hO T) = ofSpan S
    refine Eq.trans (dualSpan_eq_of_pushouts hO T (IsPushout.of_hasPushout T.l T.r) po) ?_
    apply ofSpan_eq_iff.mpr
    exact ⟨Iso.refl _, by simp [dualSpanOfPushout, l], by simp [dualSpanOfPushout, r]⟩

private instance dualQuillen_essSurj (hO : Usual EO) :
    (dualQuillen (E := E) hO).EssSurj where
  mem_essImage X := ⟨⟨X.obj.unop⟩, ⟨Iso.refl _⟩⟩

private def dualQuillenEquivalence (hA : Usual E) (hO : Usual EO) :
    QuillenCategory E ≌ QuillenCategory EO := by
  letI : (dualQuillen (E := E) hO).IsEquivalence :=
    ⟨dualQuillen_faithful hO, dualQuillen_full hA hO, dualQuillen_essSurj hO⟩
  exact (dualQuillen hO).asEquivalence

private theorem dualQuillen_epiSpan (hO : Usual EO) {X Y : QuillenCategory E}
    {f : Y.obj ⟶ X.obj} (hf : E.AdmissibleEpi f) [Epi f] :
    (dualQuillen (E := E) hO).map (ofSpan (QuillenCategory.epiSpan hf) : X ⟶ Y) =
      ofSpan (graphMono hO f.op) := by
  let S := QuillenCategory.epiSpan hf
  have p : IsPushout S.l S.r (𝟙 X.obj) f := IsPushout.of_id_snd
  change ofSpan (dualSpan hO S) = _
  refine Eq.trans (dualSpan_eq_of_pushouts hO S (IsPushout.of_hasPushout S.l S.r) p) ?_
  rfl

/-- Applying an exact functor to a pushed-out span gives the corresponding pushed-out image span. -/
private theorem dualQuillen_naturality
    {C D : Type u} [SmallCategory C] [Abelian C] [SmallCategory D] [Abelian D]
    {EC : ExactStructure C} {ED : ExactStructure D}
    {ECO : ExactStructure Cᵒᵖ} {EDO : ExactStructure Dᵒᵖ}
    (hCO : Usual ECO) (hDO : Usual EDO) {F : C ⥤ D}
    (hF : EC.IsExactFunctor ED F) (hFO : ECO.IsExactFunctor EDO F.op)
    [PreservesFiniteColimits F] :
    QuillenCategory.map hF ⋙ dualQuillen hDO =
      dualQuillen hCO ⋙ QuillenCategory.map hFO := by
  refine CategoryTheory.Functor.hext (fun X => rfl) ?_
  intro X Y f
  obtain ⟨S, rfl⟩ := QuillenCategory.exists_span f
  let T := QuillenCategory.mapSpan hF S
  let s := IsPushout.of_hasPushout S.l S.r
  have sm : IsPushout T.l T.r (F.map (pushout.inl S.l S.r)) (F.map (pushout.inr S.l S.r)) := s.map F
  apply heq_of_eq
  change ofSpan (X := ⟨op (F.obj X.obj)⟩) (Y := ⟨op (F.obj Y.obj)⟩) (dualSpan hDO T) =
    ofSpan (QuillenCategory.mapSpan hFO (dualSpan hCO S))
  refine Eq.trans (dualSpan_eq_of_pushouts hDO T (IsPushout.of_hasPushout T.l T.r) sm) ?_
  rfl

private theorem map_graphMono
    {C D : Type u} [SmallCategory C] [Abelian C] [SmallCategory D] [Abelian D]
    {EC : ExactStructure C} {ED : ExactStructure D} {F : C ⥤ D}
    (hF : EC.IsExactFunctor ED F) (hC : Usual EC) (hD : Usual ED)
    {X Y : C} (i : X ⟶ Y) [Mono i] [Mono (F.map i)] :
    (QuillenCategory.map hF).map (ofSpan (X := ⟨X⟩) (Y := ⟨Y⟩) (graphMono hC i)) =
      ofSpan (X := ⟨F.obj X⟩) (Y := ⟨F.obj Y⟩) (graphMono hD (F.map i)) := by
  rw [map_ofSpan]
  apply ofSpan_eq_iff.mpr
  exact ⟨Iso.refl _, by simp [QuillenCategory.mapSpan, graphMono], by simp [QuillenCategory.mapSpan, graphMono]⟩

end OppositeQuillen

private theorem transportOfEquivalences
    {C C' D D' : Type u} [SmallCategory C] [SmallCategory C'] [SmallCategory D] [SmallCategory D']
    {F : C ⥤ D} {G : C' ⥤ D'} (eC : C ≌ C') (eD : D ≌ D')
    (β : F ⋙ eD.functor ≅ eC.functor ⋙ G) {X Y : D} (a : X ⟶ Y)
    (h : Weak (StructuredArrow.map (T := G) (eD.functor.map a))) :
    Weak (StructuredArrow.map (T := F) a) := by
  let E (Z : D) : StructuredArrow Z F ⥤ StructuredArrow (eD.functor.obj Z) G :=
    StructuredArrow.map₂ (𝟙 (eD.functor.obj Z)) β.hom
  have hE (Z : D) : Weak (E Z) :=
    weakEquivalenceOfEquivalence (E Z).asEquivalence
  let L := StructuredArrow.map (T := F) a ⋙ E X
  let R := E Y ⋙ StructuredArrow.map (T := G) (eD.functor.map a)
  have α : L ≅ R := by
    refine NatIso.ofComponents (fun x => StructuredArrow.isoMk (Iso.refl _) ?_) ?_
    · change (𝟙 _ ≫ eD.functor.map (a ≫ x.hom) ≫ β.hom.app x.right) ≫ G.map (𝟙 _) =
        eD.functor.map a ≫ (𝟙 _ ≫ eD.functor.map x.hom ≫ β.hom.app x.right)
      simp [Category.assoc]
    · intro x y f
      apply StructuredArrow.hom_ext
      change eC.functor.map f.right ≫ 𝟙 _ = 𝟙 _ ≫ eC.functor.map f.right
      simp
  have hL : Weak L := weakOfNatIso α.symm (weak_comp (hE Y) h)
  exact weak_cancel_right (hE X) hL



section OppositeSerre

open Opposite

private instance serreClassOp (P : ObjectProperty A) [P.IsSerreClass] : P.op.IsSerreClass where

private theorem isoModSerre_op (P : ObjectProperty A) [P.IsSerreClass] :
    P.op.isoModSerre = P.isoModSerre.op := by
  ext X Y f
  let k := KernelFork.IsLimit.ofιUnop (kernel.ι f) (kernel.condition f) (kernelIsKernel f)
  let c := CokernelCofork.IsColimit.ofπUnop (cokernel.π f) (cokernel.condition f)
    (cokernelIsCokernel f)
  let e₁ : (kernel f).unop ≅ cokernel f.unop :=
    IsColimit.coconePointUniqueUpToIso k (colimit.isColimit (parallelPair f.unop 0))
  let e₂ : (cokernel f).unop ≅ kernel f.unop :=
    IsLimit.conePointUniqueUpToIso c (limit.isLimit (parallelPair f.unop 0))
  change (P (kernel f).unop ∧ P (cokernel f).unop) ↔ (P (kernel f.unop) ∧ P (cokernel f.unop))
  exact ⟨fun h => ⟨P.prop_of_iso e₂ h.2, P.prop_of_iso e₁ h.1⟩,
    fun h => ⟨P.prop_of_iso e₁.symm h.2, P.prop_of_iso e₂.symm h.1⟩⟩

private instance oppositeQuotientIsLocalization (P : ObjectProperty A) [P.IsSerreClass] :
    (s P).op.IsLocalization P.op.isoModSerre := by
  rw [isoModSerre_op P]
  infer_instance

private abbrev oppositeQuotientEquivalence (P : ObjectProperty A) [P.IsSerreClass] :
    (SerreQuotient.Quotient P)ᵒᵖ ≌ SerreQuotient.Quotient P.op :=
  Localization.uniq (s P).op (s P.op) P.op.isoModSerre

private theorem transportOfReversedEpi
    {EA : ExactStructure A} {ED : ExactStructure (SerreQuotient.Quotient P)}
    (hA : Usual EA) (hD : Usual ED) (hs : EA.IsExactFunctor ED (s P))
    {X Y : QuillenCategory ED} {f : Y.obj ⟶ X.obj} (hf : ED.AdmissibleEpi f) :
    Weak (StructuredArrow.map (T := Qs hs) (ofSpan (QuillenCategory.epiSpan hf) : X ⟶ Y)) := by
  let EAO := ExactStructure.abelianExactStructure Aᵒᵖ
  let EDO := ExactStructure.abelianExactStructure (SerreQuotient.Quotient P)ᵒᵖ
  let E' := ExactStructure.abelianExactStructure (SerreQuotient.Quotient P.op)
  have hAO : Usual EAO := fun _ => Iff.rfl
  have hDO : Usual EDO := fun _ => Iff.rfl
  have h' : Usual E' := fun _ => Iff.rfl
  let e := oppositeQuotientEquivalence P
  let := preservesFiniteLimits_op (s P)
  let := preservesFiniteColimits_op (s P)
  let hsO : EAO.IsExactFunctor EDO (s P).op := exact_of_preserves hAO hDO _
  let hs' : EAO.IsExactFunctor E' (s P.op) := exact_of_preserves hAO h' _
  let he : EDO.IsExactFunctor E' e.functor := exact_of_preserves hDO h' _
  let he' : E'.IsExactFunctor EDO e.inverse := exact_of_preserves h' hDO _
  let ec := dualQuillenEquivalence hA hAO
  let ed := (dualQuillenEquivalence hD hDO).trans (QuillenCategory.mapEquivalence e he he')
  have en : (s P).op ⋙ e.functor ≅ s P.op :=
    Localization.compUniqFunctor (s P).op (s P.op) P.op.isoModSerre
  let β : Qs hs ⋙ ed.functor ≅ ec.functor ⋙ Qs hs' :=
    calc
      Qs hs ⋙ ed.functor ≅ (Qs hs ⋙ dualQuillen hDO) ⋙ QuillenCategory.map he :=
        (CategoryTheory.Functor.associator _ _ _).symm
      _ ≅ (dualQuillen hAO ⋙ QuillenCategory.map hsO) ⋙ QuillenCategory.map he :=
        CategoryTheory.Functor.isoWhiskerRight (eqToIso (dualQuillen_naturality hAO hDO hs hsO)) _
      _ ≅ dualQuillen hAO ⋙ (QuillenCategory.map hsO ⋙ QuillenCategory.map he) :=
        CategoryTheory.Functor.associator _ _ _
      _ ≅ dualQuillen hAO ⋙ QuillenCategory.map (exact_comp hsO he) :=
        CategoryTheory.Functor.isoWhiskerLeft _ (eqToIso (QuillenCategory.map_comp hsO he _).symm)
      _ ≅ ec.functor ⋙ Qs hs' :=
        CategoryTheory.Functor.isoWhiskerLeft _ (QuillenCategory.mapNatIso (exact_comp hsO he) hs' en)
  apply transportOfEquivalences ec ed β
  have : Epi f := ED.epi_of_admissibleEpi hf
  have : Mono (e.functor.map f.op) := e.functor.map_mono f.op
  change Weak (StructuredArrow.map (T := Qs hs')
    ((QuillenCategory.map he).map ((dualQuillen hDO).map (ofSpan (QuillenCategory.epiSpan hf) : X ⟶ Y))))
  rw [dualQuillen_epiSpan hDO hf, map_graphMono he hDO h']
  exact transportOfMono (Qs hs') h' (zeroTransport_canonical hAO h') (e.functor.map f.op)

end OppositeSerre

theorem commaTransport : Specs.D04Transport.CommaTransport.{u} := by
  intro A _ _ P _ EA ED hA hD hs Q hQ X Y a
  have h := induced_eq_map hQ
  subst Q
  obtain ⟨S, rfl⟩ := QuillenCategory.exists_span a
  have : Mono S.r := ExactStructure.mono_of_admissibleMono ED S.wr
  rw [span_factorization hD S]
  apply weakOfNatIso (precomposeCompIso (Qs hs) _ _).symm
  exact weak_comp
    (transportOfMono (Qs hs) hD (zeroTransport_canonical hA hD) S.r)
    (transportOfReversedEpi hA hD hs (X := ⟨X⟩) (Y := ⟨S.apex⟩)
      (f := S.l) S.wl)


end

end KTheoryFoundations.SerreCommaTransport
