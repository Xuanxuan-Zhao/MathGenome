import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Exact.StabilizedIntervalProjection
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.QuillenCategory
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.MarkedIntervals
import Mathlib.CategoryTheory.Adjunction.FullyFaithful

/-! Quotient spans of marked intervals and their common-summand stabilization. -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor
open scoped ZeroObject

universe u v

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

namespace KTheoryFoundations.IntervalProjection

open Specs.IntervalProjection Specs.MarkedIntervals
open Specs.MarkedIntervals.Action.Stabilized
open QuillenCategory (ofSpan)
attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

variable {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
variable {A : ExactStructure E}

private abbrev left {I J : Marked A} (f : I ⟶ J) := leftLeg A f.hom
private abbrev right {I J : Marked A} (f : I ⟶ J) := rightLeg A f.hom

private lemma left_admissible {I J : Marked A} (f : I ⟶ J) : A.AdmissibleMono (left f) :=
  f.hom.leftLeg.property

private lemma right_admissible {I J : Marked A} (f : I ⟶ J) : A.AdmissibleMono (right f) :=
  f.hom.rightLeg.property

private lemma nesting {I J : Marked A} (f : I ⟶ J) :
    left f ≫ I.complex.f ≫ right f = J.complex.f :=
  bare_factors A f.hom

private def nest {I J : Marked A} (l : J.complex.X₁ ⟶ I.complex.X₁)
    (r : I.complex.X₂ ⟶ J.complex.X₂) (hl : A.AdmissibleMono l)
    (hr : A.AdmissibleMono r) (w : l ≫ I.complex.f ≫ r = J.complex.f) : I ⟶ J :=
  InducedCategory.homMk ⟨⟨l, hl⟩, ⟨r, hr⟩, WideSubcategory.hom_ext _ w⟩

private lemma nest_ext {I J : Marked A} {f g : I ⟶ J}
    (h₁ : left f = left g) (h₂ : right f = right g) : f = g :=
  InducedCategory.hom_ext (bare_hom_ext A h₁ h₂)

private instance markedEpi (I : Marked A) : Epi I.complex.g :=
  A.epi_of_admissibleEpi (A.admissibleEpi_g I.conflation)

private instance markedMono (I : Marked A) : Mono I.complex.f :=
  A.mono_of_admissibleMono (A.admissibleMono_f I.conflation)

private lemma conflation_mono {X Y Z : E} {i : X ⟶ Y} {p : Y ⟶ Z} {w : i ≫ p = 0}
    (h : A.IsConflation (ShortComplex.mk i p w)) : A.AdmissibleMono i :=
  ⟨Z, p, w, h⟩

private lemma conflation_epi {X Y Z : E} {i : X ⟶ Y} {p : Y ⟶ Z} {w : i ≫ p = 0}
    (h : A.IsConflation (ShortComplex.mk i p w)) : A.AdmissibleEpi p :=
  ⟨X, i, w, h⟩

private lemma conflation_replace_inclusion {S : ShortComplex E} (hS : A.IsConflation S)
    {i : S.X₁ ⟶ S.X₂} {w : i ≫ S.g = 0} (hi : i = S.f) :
    A.IsConflation (ShortComplex.mk i S.g w) :=
  hi.symm ▸ hS

/-- Quotienting a chain of two admissible inclusions by its first object
gives a bicartesian square and the same last cokernel. -/
private lemma successive {X Y Z U V W : E}
    {i : X ⟶ Y} {j : Y ⟶ Z} {p : Y ⟶ U} {d : Z ⟶ V} {s : Z ⟶ W}
    {wi : i ≫ p = 0} {wd : (i ≫ j) ≫ d = 0} {ws : j ≫ s = 0}
    (hi : A.IsConflation (ShortComplex.mk i p wi))
    (hd : A.IsConflation (ShortComplex.mk (i ≫ j) d wd))
    (hs : A.IsConflation (ShortComplex.mk j s ws)) :
    ∃ (a : U ⟶ V) (b : V ⟶ W) (w : a ≫ b = 0),
      IsPullback j p d a ∧ d ≫ b = s ∧ A.IsConflation (ShortComplex.mk a b w) := by
  letI : Epi p := A.epi_of_admissibleEpi (conflation_epi hi)
  letI : Epi d := A.epi_of_admissibleEpi (conflation_epi hd)
  letI : Mono j := A.mono_of_admissibleMono (conflation_mono hs)
  obtain ⟨a, ha⟩ := CokernelCofork.IsColimit.desc' (A.isCokernel hi).some (j ≫ d)
    (by simpa only [Category.assoc] using wd)
  obtain ⟨b, hb⟩ := CokernelCofork.IsColimit.desc' (A.isCokernel hd).some s
    (by rw [Category.assoc, ws, comp_zero])
  change p ≫ a = j ≫ d at ha
  change d ≫ b = s at hb
  have hab : a ≫ b = 0 := (cancel_epi p).1 (by rw [← Category.assoc, ha, Category.assoc,
    hb, ws, comp_zero])
  have po : IsPushout j p d a := by
    refine IsPushout.mk' ha.symm (by intro T f g h _; exact (cancel_epi d).1 h) ?_
    intro T f g h
    have hf : (i ≫ j) ≫ f = 0 := by rw [Category.assoc, h, ← Category.assoc, wi, zero_comp]
    obtain ⟨k, hk⟩ := CokernelCofork.IsColimit.desc' (A.isCokernel hd).some f hf
    change d ≫ k = f at hk
    exact ⟨k, hk, (cancel_epi p).1 (by rw [← Category.assoc, ha, Category.assoc, hk, h])⟩
  have aa := A.admissibleMono_of_isPushout (conflation_mono hs) po
  letI : Mono a := A.mono_of_admissibleMono aa
  have pb : IsPullback j p d a := by
    refine IsPullback.mk' ha.symm (by intro T f g h _; exact (cancel_mono j).1 h) ?_
    intro T f g h
    have hf : f ≫ s = 0 := by rw [← hb, ← Category.assoc, h, Category.assoc, hab, comp_zero]
    obtain ⟨k, hk⟩ := KernelFork.IsLimit.lift' (A.isKernel hs).some f hf
    change k ≫ j = f at hk
    exact ⟨k, hk, (cancel_mono a).1 (by rw [Category.assoc, ha, ← Category.assoc, hk, h])⟩
  letI : Epi s := A.epi_of_admissibleEpi (conflation_epi hs)
  letI : Epi b := epi_of_epi_fac hb
  have co : IsColimit (CokernelCofork.ofπ b hab) := by
    apply CokernelCofork.IsColimit.ofπ'
    intro T f hf
    have hzero : j ≫ d ≫ f = 0 := by rw [← Category.assoc, ← ha, Category.assoc, hf, comp_zero]
    obtain ⟨k, hk⟩ := CokernelCofork.IsColimit.desc' (A.isCokernel hs).some (d ≫ f) hzero
    change s ≫ k = d ≫ f at hk
    exact ⟨k, (cancel_epi d).1 (by rw [← Category.assoc, hb, hk])⟩
  exact ⟨a, b, hab, pb, hb, A.conflation_of_isCokernel aa co⟩

private lemma presents_exists {I J : Marked A} (f : I ⟶ J) :
    ∃ S : QuillenCategory.Span A I.complex.X₃ J.complex.X₃, Presents A f S := by
  have hi := A.admissibleMono_comp (left_admissible f) (A.admissibleMono_f I.conflation)
  obtain ⟨D, d, wd, hd⟩ := hi
  obtain ⟨U, u, wu, hu⟩ := left_admissible f
  obtain ⟨V, v, wv, hv⟩ := right_admissible f
  have hj : (left f ≫ I.complex.f) ≫ right f = J.complex.f := by
    simpa only [Category.assoc] using nesting f
  have wJ : ((left f ≫ I.complex.f) ≫ right f) ≫ J.complex.g = 0 := by
    rw [hj, J.complex.zero]
  have hJ : A.IsConflation (ShortComplex.mk
      ((left f ≫ I.complex.f) ≫ right f) J.complex.g wJ) := by
    exact conflation_replace_inclusion J.conflation hj
  obtain ⟨r, z, wz, sq, hz, hR⟩ := successive hd hJ hv
  have hI : A.IsConflation (ShortComplex.mk I.complex.f I.complex.g I.complex.zero) := I.conflation
  obtain ⟨l₀, l, wl, _, hl, hL⟩ := successive hu hd hI
  exact ⟨⟨D, l, r, conflation_epi hL, conflation_mono hR⟩, d, wd, hd, hl, sq.w.symm⟩


private lemma presents_unique {I J : Marked A} (f : I ⟶ J)
    {S T : QuillenCategory.Span A I.complex.X₃ J.complex.X₃}
    (hS : Presents A f S) (hT : Presents A f T) :
    ofSpan (X := quotientObj A I) (Y := quotientObj A J) S = ofSpan T := by
  obtain ⟨d, wd, hd, hdl, hdr⟩ := hS
  obtain ⟨e, we, he, hel, her⟩ := hT
  letI : Epi d := A.epi_of_admissibleEpi (conflation_epi hd)
  let c := (A.isCokernel hd).some
  let c' := (A.isCokernel he).some
  let z : S.apex ≅ T.apex := c.coconePointUniqueUpToIso c'
  have hz : d ≫ z.hom = e := c.fac _ WalkingParallelPair.one
  apply QuillenCategory.ofSpan_eq_iff.2
  refine ⟨z, (cancel_epi d).1 ?_, (cancel_epi d).1 ?_⟩
  · rw [← Category.assoc, hz, hel, hdl]
  · rw [← Category.assoc, hz, her, hdr]

private lemma presents_pullback {I J : Marked A} {f : I ⟶ J}
    {S : QuillenCategory.Span A I.complex.X₃ J.complex.X₃}
    (h : Presents A f S) : PullbackLift A f S := by
  obtain ⟨d, wd, hd, hdl, hdr⟩ := h
  obtain ⟨V, v, wv, hv⟩ := right_admissible f
  have hj : (left f ≫ I.complex.f) ≫ right f = J.complex.f := by
    simpa only [Category.assoc] using nesting f
  have wJ : ((left f ≫ I.complex.f) ≫ right f) ≫ J.complex.g = 0 := by
    rw [hj, J.complex.zero]
  have hJ : A.IsConflation (ShortComplex.mk
      ((left f ≫ I.complex.f) ≫ right f) J.complex.g wJ) :=
    conflation_replace_inclusion J.conflation hj
  obtain ⟨r, z, wz, sq, hz, _⟩ := successive hd hJ hv
  letI : Epi d := A.epi_of_admissibleEpi (conflation_epi hd)
  have hr : r = S.r := (cancel_epi d).1 (sq.w.symm.trans hdr.symm)
  exact ⟨d, hr ▸ sq, hdl⟩

omit [HasFiniteBiproducts E] in
/-- The kernel in a base-change square is identified by its composition
with the map to the old middle object. -/
private lemma pullback_kernel {P B D C K : E}
    {a : P ⟶ B} {d : P ⟶ D} {p : B ⟶ C} {r : D ⟶ C}
    {i : K ⟶ B} {k : K ⟶ P} {wi : i ≫ p = 0}
    (sq : IsPullback a d p r) (hr : Mono r)
    (ki : IsLimit (KernelFork.ofι i wi)) (hk : k ≫ a = i) :
    ∃ w : k ≫ d = 0, Nonempty (IsLimit (KernelFork.ofι k w)) := by
  letI : Mono r := hr
  letI : Mono a := sq.mono_fst_of_mono
  letI : Mono i := mono_of_isLimit_fork ki
  letI : Mono k := mono_of_mono_fac hk
  have w : k ≫ d = 0 := (cancel_mono r).1 (by
    rw [Category.assoc, ← sq.w, ← Category.assoc, hk, wi, zero_comp])
  refine ⟨w, ⟨KernelFork.IsLimit.ofι' _ w ?_⟩⟩
  intro T t ht
  have hp : (t ≫ a) ≫ p = 0 := by
    rw [Category.assoc, sq.w, ← Category.assoc, ht, zero_comp]
  let l := KernelFork.IsLimit.lift' ki (t ≫ a) hp
  exact ⟨l.1, (cancel_mono a).1 (by rw [Category.assoc, hk]; exact l.2)⟩

private lemma pullback_presents {I J : Marked A} {f : I ⟶ J}
    {S : QuillenCategory.Span A I.complex.X₃ J.complex.X₃}
    (h : PullbackLift A f S) : Presents A f S := by
  obtain ⟨d, sq, hdl⟩ := h
  have hr := A.mono_of_admissibleMono S.wr
  have hd := A.admissibleEpi_of_isPullback (A.admissibleEpi_g J.conflation) sq
  have hk : (left f ≫ I.complex.f) ≫ right f = J.complex.f := by
    simpa only [Category.assoc] using nesting f
  obtain ⟨w, ⟨ki⟩⟩ := pullback_kernel sq hr (A.isKernel J.conflation).some hk
  exact ⟨d, w, A.conflation_of_isKernel hd ki, hdl, sq.w.symm⟩

private lemma presents_id (I : Marked A) :
    Presents A (𝟙 I)
      ⟨I.complex.X₃, 𝟙 _, 𝟙 _, A.admissibleEpi_id _, A.admissibleMono_id _⟩ := by
  refine ⟨I.complex.g, ?_, ?_, ?_, ?_⟩
  · change (𝟙 _ ≫ I.complex.f) ≫ I.complex.g = 0
    simp [I.complex.zero]
  · exact conflation_replace_inclusion I.conflation (Category.id_comp _)
  · simp
  · change I.complex.g ≫ 𝟙 _ = 𝟙 _ ≫ I.complex.g
    simp

private lemma presents_comp {I J K : Marked A} {f : I ⟶ J} {g : J ⟶ K}
    {S : QuillenCategory.Span A I.complex.X₃ J.complex.X₃}
    {T : QuillenCategory.Span A J.complex.X₃ K.complex.X₃}
    (hS : Presents A f S) (hT : Presents A g T)
    {P : E} {a : P ⟶ S.apex} {b : P ⟶ T.apex} (sq : IsPullback a b S.r T.l) :
    Presents A (f ≫ g) (QuillenCategory.spanOfPullback S T sq) := by
  obtain ⟨d, hd, hdl⟩ := presents_pullback hS
  obtain ⟨e, he, hel⟩ := presents_pullback hT
  have comm : d ≫ S.r = (right f ≫ e) ≫ T.l := by
    rw [Category.assoc, hel, hd.w]
  let l := sq.lift d (right f ≫ e) comm
  have la : l ≫ a = d := sq.lift_fst _ _ _
  have lb : l ≫ b = right f ≫ e := sq.lift_snd _ _ _
  have big : IsPullback (right f) (l ≫ a) (e ≫ T.l) S.r := by
    rw [la, hel]
    exact hd
  have small : IsPullback (right f) l e b := big.of_bot lb.symm sq.flip
  apply pullback_presents
  exact ⟨l, small.paste_horiz he, by
    change l ≫ a ≫ S.l = I.complex.g
    rw [← Category.assoc, la, hdl]⟩

private def chosenSpan {I J : Marked A} (f : I ⟶ J) :
    QuillenCategory.Span A I.complex.X₃ J.complex.X₃ :=
  (presents_exists f).choose

private lemma chosen_presents {I J : Marked A} (f : I ⟶ J) : Presents A f (chosenSpan f) :=
  (presents_exists f).choose_spec

/-- The quotient of a nesting is the class of its successive quotient span. -/
def quotientFunctor (A : ExactStructure E) : Marked A ⥤ QuillenCategory A where
  obj := quotientObj A
  map f := ofSpan (chosenSpan f)
  map_id I := presents_unique _ (chosen_presents _) (presents_id I)
  map_comp {I J K} f g := by
    let S := chosenSpan f
    let T := chosenSpan g
    let sq := IsPullback.of_hasPullback S.r T.l
    change ofSpan (X := quotientObj A I) (Y := quotientObj A K) (chosenSpan (f ≫ g)) =
      ofSpan (Y := quotientObj A J) S ≫ ofSpan T
    exact (presents_unique _ (chosen_presents _)
      (presents_comp (chosen_presents f) (chosen_presents g) sq)).trans
      (QuillenCategory.comp_of_pullback (X := quotientObj A I) (Y := quotientObj A J)
        (Z := quotientObj A K) S T sq).symm

private lemma quotient_map {I J : Marked A} {f : I ⟶ J}
    {S : QuillenCategory.Span A I.complex.X₃ J.complex.X₃} (h : Presents A f S) :
    (quotientFunctor A).map f = ofSpan S :=
  presents_unique f (chosen_presents f) h

theorem quotientFunctor_projects (A : ExactStructure E) : Projects A (quotientFunctor A) := by
  refine ⟨fun _ => rfl, ?_⟩
  intro I J f a
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact ⟨fun h => ⟨chosenSpan f, chosen_presents f, h⟩,
    fun ⟨_, h, e⟩ => (quotient_map h).trans e⟩

theorem quotientProjection : Specs.IntervalProjection.QuotientProjection.{u, v} :=
  fun A => ⟨quotientFunctor A, quotientFunctor_projects A⟩

private lemma quotient_eq {q : Marked A ⥤ QuillenCategory A} (hq : Projects A q) :
    q = quotientFunctor A := by
  obtain ⟨h, hm⟩ := hq
  apply Functor.hext h
  intro I J f
  exact ((conj_eqToHom_iff_heq _ _ (h I).symm (h J).symm).1
    ((hm f _).2 ⟨chosenSpan f, chosen_presents f, rfl⟩).symm).symm

private lemma eqToHom_eq_span {X Y : E} (h : X = Y) :
    eqToHom (congrArg (fun Z : E => (⟨Z⟩ : QuillenObject A)) h) =
      ofSpan (X := ⟨X⟩) (Y := ⟨Y⟩) (QuillenCategory.isoSpan (A := A) (eqToIso h)) := by
  cases h
  rfl

private lemma quotient_iso_id {I J : Marked A} (f : I ⟶ J)
    (h : I.complex.X₃ = J.complex.X₃) (hr : IsIso (right f))
    (over : right f ≫ J.complex.g = I.complex.g ≫ eqToHom h) :
    (quotientFunctor A).map f =
      eqToHom (congrArg (fun X : E => (⟨X⟩ : QuillenObject A)) h) := by
  rw [eqToHom_eq_span (A := A) h]
  letI := hr
  apply quotient_map (f := f) (S := QuillenCategory.isoSpan (eqToIso h))
  apply pullback_presents
  letI : IsIso (QuillenCategory.isoSpan (A := A) (eqToIso h)).r := by
    change IsIso (eqToHom h)
    infer_instance
  exact ⟨I.complex.g, IsPullback.of_horiz_isIso ⟨over⟩, Category.comp_id _⟩

private lemma quotient_map_unit (I : Marked A) :
    (quotientFunctor A).map ((markedAction A).unit I).hom = 𝟙 (quotientObj A I) := by
  refine (quotient_iso_id (A := A) ((markedAction A).unit I).hom rfl ?_ ?_).trans (eqToHom_refl _ _)
  · change IsIso (Specs.C07.leftUnit I.complex.X₂).hom
    infer_instance
  · change biprod.snd ≫ I.complex.g = (biprod.snd ≫ I.complex.g) ≫ 𝟙 _
    rw [Category.comp_id]

private lemma quotient_map_assoc (T U : E) (I : Marked A) :
    (quotientFunctor A).map ((markedAction A).assoc T U I).hom = 𝟙 (quotientObj A I) := by
  refine (quotient_iso_id (A := A) ((markedAction A).assoc T U I).hom rfl ?_ ?_).trans (eqToHom_refl _ _)
  · change IsIso (biprod.associator T U I.complex.X₂).hom
    infer_instance
  · change (biprod.associator T U I.complex.X₂).hom ≫ biprod.snd ≫ biprod.snd ≫ I.complex.g =
      (biprod.snd ≫ I.complex.g) ≫ 𝟙 _
    simp

private lemma quotient_map_change {T U : E} (e : T ≅ U) (I : Marked A) :
    (quotientFunctor A).map ((markedAction A).map e (𝟙 I)) = 𝟙 (quotientObj A I) := by
  refine (quotient_iso_id (A := A) ((markedAction A).map e (𝟙 I)) rfl ?_ ?_).trans (eqToHom_refl _ _)
  · change IsIso (biprod.mapIso e (Iso.refl I.complex.X₂)).hom
    infer_instance
  · change biprod.map e.hom (𝟙 I.complex.X₂) ≫ biprod.snd ≫ I.complex.g =
      (biprod.snd ≫ I.complex.g) ≫ 𝟙 _
    simp

private lemma quotient_map_translate (T : E) {I J : Marked A} (f : I ⟶ J) :
    (quotientFunctor A).map ((markedAction A).map (Iso.refl T) f) =
      (quotientFunctor A).map f := by
  change _ = ofSpan (X := quotientObj A I) (Y := quotientObj A J) (chosenSpan f)
  apply quotient_map
  obtain ⟨d, w, h, hl, hr⟩ := chosen_presents f
  let K : Marked A := ⟨ShortComplex.mk (left f ≫ I.complex.f) d w, h⟩
  have e : left ((markedAction A).map (Iso.refl T) f) ≫ (markedAdd A T I).complex.f =
      (markedAdd A T K).complex.f := by
    change biprod.map (𝟙 T) (left f) ≫ biprod.map (𝟙 T) I.complex.f =
      biprod.map (𝟙 T) (left f ≫ I.complex.f)
    simp
  have hc : (left ((markedAction A).map (Iso.refl T) f) ≫ (markedAdd A T I).complex.f) ≫
      (biprod.snd ≫ d) = 0 := by
    rw [e]
    exact (markedAdd A T K).complex.zero
  refine ⟨biprod.snd ≫ d, hc, ?_, ?_, ?_⟩
  · exact conflation_replace_inclusion (markedAdd A T K).conflation e
  · change (biprod.snd ≫ d) ≫ (chosenSpan f).l = biprod.snd ≫ I.complex.g
    rw [Category.assoc, hl]
  · change (biprod.snd ≫ d) ≫ (chosenSpan f).r =
      biprod.map (𝟙 T) (right f) ≫ biprod.snd ≫ J.complex.g
    rw [Category.assoc, hr, biprod.map_snd_assoc]
    rfl

/-- The stabilized projection forgets the denominator and uses the
quotient span of the representative's interval arrow. -/
def stabilizedFunctor (A : ExactStructure E) : StabilizedMarked A ⥤ QuillenCategory A where
  obj X := quotientObj A X.interval
  map {X Y} := Quotient.lift (fun (f : Rep (markedAction A) X Y) =>
    (quotientFunctor A).map (X := markedAdd A f.summand X.interval) f.leg) (by
    rintro f g ⟨e, _, h⟩
    rw [← h, Functor.map_comp, quotient_map_change]
    exact Category.id_comp _)
  map_id X := quotient_map_unit X.interval
  map_comp {X Y Z} f g := Quotient.inductionOn₂ f g fun r s => by
    change (quotientFunctor A).map (X := markedAdd A (s.summand ⊞ r.summand) X.interval)
      ((compRep r s).leg) =
      (quotientFunctor A).map r.leg ≫
        (quotientFunctor A).map (X := markedAdd A s.summand Y.interval) s.leg
    dsimp only [compRep]
    simp only [Functor.map_comp, quotient_map_assoc, quotient_map_translate]
    exact Category.id_comp _

private lemma stabilized_map_rep {X Y : StabilizedMarked A} (f : Rep (markedAction A) X Y) :
    (stabilizedFunctor A).map (represented f) =
      (quotientFunctor A).map (X := markedAdd A f.summand X.interval) f.leg := rfl

theorem stabilizedFunctor_stabilizes (A : ExactStructure E) :
    Stabilizes A (quotientFunctor A) (stabilizedFunctor A) := by
  refine ⟨fun _ => rfl, fun _ _ => rfl, ?_⟩
  intros
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id, stabilized_map_rep]

theorem stabilizedProjection : Specs.IntervalProjection.StabilizedProjection.{u,v} := by
  intro E _ _ _ A q hq
  cases quotient_eq hq
  exact ⟨stabilizedFunctor A, stabilizedFunctor_stabilizes A⟩

private lemma quotient_has_presentation {I J : Marked A} {f : I ⟶ J}
    {S : QuillenCategory.Span A I.complex.X₃ J.complex.X₃}
    (h : (quotientFunctor A).map f = ofSpan S) : Presents A f S := by
  change ofSpan (X := quotientObj A I) (Y := quotientObj A J) (chosenSpan f) = ofSpan S at h
  obtain ⟨e, el, er⟩ := QuillenCategory.ofSpan_eq_iff.1 h
  obtain ⟨d, w, hd, hl, hr⟩ := chosen_presents f
  have w' : (left f ≫ I.complex.f) ≫ (d ≫ e.hom) = 0 := by
    rw [← Category.assoc, w, zero_comp]
  refine ⟨d ≫ e.hom, w', A.conflation_of_iso (S := ShortComplex.mk (left f ≫ I.complex.f) d w)
    (ShortComplex.isoMk (Iso.refl _) (Iso.refl _) e (by simp) (by simp)) hd, ?_, ?_⟩
  · change (d ≫ e.hom) ≫ S.l = I.complex.g
    rw [Category.assoc, el, hl]
  · change (d ≫ e.hom) ≫ S.r = right f ≫ J.complex.g
    rw [Category.assoc, er, hr]

/-- If the middle term is an inverse image of a span, its source kernel
contains the old kernel, with the indicated admissible inclusion. -/
private lemma nesting_of_pullback {I J : Marked A}
    (S : QuillenCategory.Span A I.complex.X₃ J.complex.X₃)
    {a : I.complex.X₂ ⟶ J.complex.X₂} {d : I.complex.X₂ ⟶ S.apex}
    (sq : IsPullback a d J.complex.g S.r) (hd : d ≫ S.l = I.complex.g) :
    ∃ f : I ⟶ J, right f = a ∧ PullbackLift A f S := by
  obtain ⟨ad, aa⟩ := QuillenCategory.admissible_projections S.wr
    (A.admissibleEpi_g J.conflation) sq.flip
  have z : J.complex.f ≫ J.complex.g = (0 : J.complex.X₁ ⟶ S.apex) ≫ S.r := by
    rw [J.complex.zero, zero_comp]
  let i := sq.lift J.complex.f 0 z
  have ia : i ≫ a = J.complex.f := sq.lift_fst _ _ _
  have id : i ≫ d = 0 := sq.lift_snd _ _ _
  have ip : i ≫ I.complex.g = 0 := by rw [← hd, ← Category.assoc, id, zero_comp]
  obtain ⟨l, hl⟩ := KernelFork.IsLimit.lift' (A.isKernel I.conflation).some i ip
  change l ≫ I.complex.f = i at hl
  have ha : (l ≫ I.complex.f) ≫ a = J.complex.f := by rw [hl, ia]
  obtain ⟨w, ⟨kl⟩⟩ := pullback_kernel sq (A.mono_of_admissibleMono S.wr)
    (A.isKernel J.conflation).some ha
  -- Pull the kernel of the span's deflation back along the new middle projection.
  obtain ⟨F, k, wk, hk⟩ := S.wl
  obtain ⟨n, hn⟩ := KernelFork.IsLimit.lift' (A.isKernel hk).some (I.complex.f ≫ d) (by
    rw [Category.assoc, hd, I.complex.zero])
  change n ≫ k = I.complex.f ≫ d at hn
  have sq' : IsPullback I.complex.f n d k := by
    refine IsPullback.mk' hn.symm (by intro T f g h _; exact (cancel_mono I.complex.f).1 h) ?_
    intro T b c h
    have bp : b ≫ I.complex.g = 0 := by
      rw [← hd, ← Category.assoc, h, Category.assoc, wk, comp_zero]
    obtain ⟨x, hx⟩ := KernelFork.IsLimit.lift' (A.isKernel I.conflation).some b bp
    change x ≫ I.complex.f = b at hx
    letI : Mono k := A.mono_of_admissibleMono (conflation_mono hk)
    exact ⟨x, hx, (cancel_mono k).1 (by rw [Category.assoc, hn, ← Category.assoc, hx, h])⟩
  have nn := A.admissibleEpi_of_isPullback ad sq'
  have ln : l ≫ n = 0 := by
    letI : Mono k := A.mono_of_admissibleMono (conflation_mono hk)
    apply (cancel_mono k).1
    rw [Category.assoc, hn, ← Category.assoc, hl, id, zero_comp]
  have kn : IsLimit (KernelFork.ofι l ln) := by
    letI : Mono l := mono_of_mono_fac (show l ≫ (I.complex.f ≫ a) = J.complex.f by
      simpa only [Category.assoc] using ha)
    apply KernelFork.IsLimit.ofι'
    intro T b hb
    have z : (b ≫ I.complex.f) ≫ d = 0 := by
      rw [Category.assoc, ← hn, ← Category.assoc, hb, zero_comp]
    obtain ⟨x, hx⟩ := KernelFork.IsLimit.lift' kl (b ≫ I.complex.f) z
    change x ≫ (l ≫ I.complex.f) = b ≫ I.complex.f at hx
    exact ⟨x, (cancel_mono I.complex.f).1 (by rw [Category.assoc]; exact hx)⟩
  have al : A.AdmissibleMono l := conflation_mono (A.conflation_of_isKernel (S := ShortComplex.mk l n ln) nn kn)
  let f := nest l a al aa (by simpa only [Category.assoc] using ha)
  exact ⟨f, rfl, d, sq, hd⟩

private lemma span_lift_exists (J : Marked A) (C : E)
    (S : QuillenCategory.Span A C J.complex.X₃) :
    ∃ (I : Marked A) (h : I.complex.X₃ = C) (f : I ⟶ J), PullbackLift A f (h ▸ S) := by
  obtain ⟨B, b, d, sq, hd⟩ := A.admissibleEpi_pullback (A.admissibleEpi_g J.conflation) S.r
  obtain ⟨K, i, w, hi⟩ := A.admissibleEpi_comp hd S.wl
  let I : Marked A := ⟨ShortComplex.mk i (d ≫ S.l) w, hi⟩
  obtain ⟨f, _, hf⟩ := nesting_of_pullback (I := I) (J := J) S sq rfl
  exact ⟨I, rfl, f, hf⟩

private lemma nesting_cancel {I J K : Marked A} {f g : I ⟶ J} (h : J ⟶ K)
    (e : f ≫ h = g ≫ h) : f = g := by
  have er : right f = right g := by
    letI := A.mono_of_admissibleMono (right_admissible h)
    exact (cancel_mono (right h)).1 (congrArg right e)
  apply nest_ext _ er
  letI := A.mono_of_admissibleMono (right_admissible f)
  apply (cancel_mono (I.complex.f ≫ right f)).1
  rw [nesting f, er, nesting g]

private lemma quotient_factor {I J K : Marked A} (f : I ⟶ J)
    {S : QuillenCategory.Span A I.complex.X₃ J.complex.X₃} (hf : PullbackLift A f S)
    (g : quotientObj A K ⟶ quotientObj A I) (φ : K ⟶ J)
    (hφ : (quotientFunctor A).map φ = g ≫ (quotientFunctor A).map f) :
    ∃ k : K ⟶ I, (quotientFunctor A).map k = g ∧ k ≫ f = φ := by
  obtain ⟨T, rfl⟩ := QuillenCategory.exists_span g
  rw [quotient_map (pullback_presents hf)] at hφ
  let ps := IsPullback.of_hasPullback T.r S.l
  let U := QuillenCategory.spanOfPullback T S ps
  have hU : (quotientFunctor A).map φ = ofSpan U := hφ.trans
    (QuillenCategory.comp_of_pullback (X := quotientObj A K) (Y := quotientObj A I)
      (Z := quotientObj A J) T S ps)
  obtain ⟨d, sq, hd⟩ := hf
  obtain ⟨m, ms, mh⟩ := presents_pullback (quotient_has_presentation hU)
  let a := pullback.fst T.r S.l
  let b := pullback.snd T.r S.l
  have mw : right φ ≫ J.complex.g = (m ≫ b) ≫ S.r := by
    rw [Category.assoc]
    exact ms.w
  let r := sq.lift (right φ) (m ≫ b) mw
  have ra : r ≫ right f = right φ := sq.lift_fst _ _ _
  have rd : r ≫ d = m ≫ b := sq.lift_snd _ _ _
  have big : IsPullback (r ≫ right f) m J.complex.g (b ≫ S.r) := by
    rw [ra]
    exact ms
  have small : IsPullback r m d b := big.of_right rd sq
  have ip : IsPullback r (m ≫ a) I.complex.g T.r := by
    rw [← hd]
    exact small.paste_vert ps.flip
  obtain ⟨k, hk, kl⟩ := nesting_of_pullback T ip (by
    change (m ≫ a) ≫ T.l = K.complex.g
    rw [Category.assoc]
    exact mh)
  refine ⟨k, quotient_map (pullback_presents kl), ?_⟩
  have hright : right (k ≫ f) = right φ := by
    change right k ≫ right f = right φ
    rw [hk, ra]
  apply nest_ext _ hright
  letI := A.mono_of_admissibleMono (right_admissible φ)
  apply (cancel_mono (K.complex.f ≫ right φ)).1
  rw [← hright, nesting (k ≫ f), hright, nesting φ]

private lemma quotient_cartesian {I J : Marked A} (f : I ⟶ J)
    {S : QuillenCategory.Span A I.complex.X₃ J.complex.X₃} (hf : PullbackLift A f S) :
    (quotientFunctor A).IsStronglyCartesian ((quotientFunctor A).map f) f where
  universal_property' {K} g φ := by
    intro h
    have hφ := (IsHomLift.eq_of_isHomLift (quotientFunctor A)
      (g ≫ (quotientFunctor A).map f) φ).symm
    obtain ⟨k, hk, hc⟩ := quotient_factor f hf g φ hφ
    refine ⟨k, ⟨?_, hc⟩, fun l hl => nesting_cancel f (hl.2.trans hc.symm)⟩
    rw [← hk]
    infer_instance

private lemma stabilized_map_zero {I J : Marked A} (L : E) (f : I ⟶ J) :
    (stabilizedFunctor A).map (zeroLift A L f) = (quotientFunctor A).map f := by
  unfold zeroLift
  rw [stabilized_map_rep, Functor.map_comp, quotient_map_unit]
  exact Category.id_comp _

private lemma comp_zeroLift {X : StabilizedMarked A} {I J : Marked A} {L : E}
    (r : Rep (markedAction A) X ⟨L, I⟩) (f : I ⟶ J) :
    represented r ≫ zeroLift A L f =
      represented (Y := ⟨L, J⟩) ⟨r.summand, r.base, r.leg ≫ f⟩ := by
  unfold zeroLift
  rw [represented_comp]
  obtain ⟨e, eb, el⟩ := comp_id_related r
  apply (represented_eq_iff _ _).2
  refine ⟨e, eb, ?_⟩
  have h := congrArg (· ≫ f) el
  simpa only [compRep, idRep, Category.assoc] using h

private lemma stabilized_cartesian {I J : Marked A} (L : E) (f : I ⟶ J)
    {S : QuillenCategory.Span A I.complex.X₃ J.complex.X₃} (hf : PullbackLift A f S) :
    (stabilizedFunctor A).IsStronglyCartesian
      ((stabilizedFunctor A).map (zeroLift A L f)) (zeroLift A L f) where
  universal_property' {X} g φ := by
    intro hh
    have hφ := (IsHomLift.eq_of_isHomLift (stabilizedFunctor A)
      (g ≫ (stabilizedFunctor A).map (zeroLift A L f)) φ).symm
    induction φ using Quotient.inductionOn with
    | _ r =>
      rw [stabilized_map_rep, stabilized_map_zero] at hφ
      obtain ⟨k, hk, hcomp⟩ := quotient_factor (K := markedAdd A r.summand X.interval) f hf g r.leg hφ
      let s : Rep (markedAction A) X ⟨L, I⟩ := ⟨r.summand, r.base, k⟩
      have ss : represented s ≫ zeroLift A L f = represented r := by
        rw [comp_zeroLift]
        exact congrArg (fun l => represented (Y := ⟨L, J⟩) ⟨r.summand, r.base, l⟩) hcomp
      refine ⟨represented s, ⟨?_, ss⟩, ?_⟩
      · have hm : (stabilizedFunctor A).map (represented s) = g := hk
        rw [← hm]
        infer_instance
      · intro t ht
        induction t using Quotient.inductionOn with
        | _ t =>
          have h := ht.2.trans ss.symm
          rw [comp_zeroLift, comp_zeroLift] at h
          obtain ⟨e, eb, el⟩ := (represented_eq_iff _ _).1 h
          refine (represented_eq_iff _ _).2 ⟨e, eb, nesting_cancel f ?_⟩
          simpa only [Category.assoc] using el

/-- The pullback lift of a given representative projects to the given span class. -/
theorem quotientFunctor_map_of_pullback {I J : Marked A} {f : I ⟶ J}
    {S : QuillenCategory.Span A I.complex.X₃ J.complex.X₃} (hf : PullbackLift A f S) :
    (quotientFunctor A).map f = ofSpan S :=
  quotient_map (pullback_presents hf)

theorem stabilizedFunctor_map_zeroLift {I J : Marked A} (L : E) (f : I ⟶ J) :
    (stabilizedFunctor A).map (zeroLift A L f) = (quotientFunctor A).map f :=
  stabilized_map_zero L f

theorem liftsSpans (A : ExactStructure E) :
    LiftsSpans A (quotientFunctor A) (stabilizedFunctor A) :=
  ⟨span_lift_exists, fun f S hf => ⟨quotient_cartesian f (S := S) hf, fun L => stabilized_cartesian L f hf⟩⟩

theorem quotientFunctor_isFibered (A : ExactStructure E) : (quotientFunctor A).IsFibered := by
  apply IsFibered.of_exists_isStronglyCartesian
  intro J R h
  obtain ⟨C⟩ := R
  obtain ⟨S, rfl⟩ := QuillenCategory.exists_span h
  obtain ⟨I, h, f, hf⟩ := span_lift_exists J C S
  subst C
  exact ⟨I, f, quotient_map (pullback_presents hf) ▸ quotient_cartesian f hf⟩

theorem stabilizedFunctor_isFibered (A : ExactStructure E) :
    (stabilizedFunctor A).IsFibered := by
  apply IsFibered.of_exists_isStronglyCartesian
  intro Y R h
  obtain ⟨C⟩ := R
  obtain ⟨S, rfl⟩ := QuillenCategory.exists_span h
  obtain ⟨I, h, f, hf⟩ := span_lift_exists Y.interval C S
  subst C
  have eq : (stabilizedFunctor A).map (zeroLift A Y.denominator f) =
      ofSpan (X := quotientObj A I) (Y := quotientObj A Y.interval) S :=
    (stabilized_map_zero _ _).trans (quotient_map (pullback_presents hf))
  exact ⟨⟨Y.denominator, I⟩, zeroLift A Y.denominator f,
    eq ▸ stabilized_cartesian Y.denominator f hf⟩

private lemma fixed_map_vertical {C : E} {I J : Fixed A C} (f : I ⟶ J) :
    (quotientFunctor A).map ((Fixed.toMarked A C).map f) =
      𝟙 (⟨C⟩ : QuillenObject A) := by
  refine (quotient_iso_id (A := A) ((Fixed.toMarked A C).map f) rfl ?_ ?_).trans
    (eqToHom_refl _ _)
  · change IsIso (Fixed.Hom.right f).hom
    infer_instance
  · change (Fixed.Hom.right f).hom ≫ J.projection = I.projection ≫ 𝟙 C
    rw [Category.comp_id, Fixed.Hom.over]

private lemma vertical_from_fixed {C : E} {I J : Fixed A C}
    (f : I.marked ⟶ J.marked)
    (h : (quotientFunctor A).map f = 𝟙 (⟨C⟩ : QuillenObject A)) :
    ∃ k : I ⟶ J, (Fixed.toMarked A C).map k = f := by
  let X := I.marked
  let Y := J.marked
  let S : QuillenCategory.Span A X.complex.X₃ Y.complex.X₃ :=
    ⟨C, 𝟙 C, 𝟙 C, A.admissibleEpi_id _, A.admissibleMono_id _⟩
  have hs : (quotientFunctor A).map f = ofSpan S := h
  obtain ⟨d, sq, hd⟩ := presents_pullback (quotient_has_presentation hs)
  letI : IsIso S.r := by change IsIso (𝟙 C); infer_instance
  letI : IsIso (right f) := sq.isIso_fst_of_isIso
  let b := asIso (right f)
  have ho : right f ≫ Y.complex.g = X.complex.g :=
    sq.w.trans (by change d ≫ 𝟙 C = X.complex.g; exact hd)
  obtain ⟨l, hl⟩ := KernelFork.IsLimit.lift' (A.isKernel Y.conflation).some
    (X.complex.f ≫ right f) (by rw [Category.assoc, ho, X.complex.zero])
  change l ≫ Y.complex.f = X.complex.f ≫ right f at hl
  have h₁ : l ≫ left f = 𝟙 X.complex.X₁ := by
    apply (cancel_mono (X.complex.f ≫ right f)).1
    rw [Category.assoc, nesting f, hl, Category.id_comp]
  have h₂ : left f ≫ l = 𝟙 Y.complex.X₁ := by
    apply (cancel_mono Y.complex.f).1
    rw [Category.assoc, hl, nesting f]
    exact (Category.id_comp _).symm
  let k : I ⟶ J := (⟨⟨l, left f, h₁, h₂⟩, b, hl, ho⟩ : Fixed.Hom I J)
  exact ⟨k, nest_ext rfl rfl⟩

private lemma marked_fixed_object (I : Marked A) (C : E) (h : I.complex.X₃ = C) :
    ∃ J : Fixed A C, J.marked = I := by
  cases I with
  | mk S c =>
    cases S with
    | @mk X Y Z i p w =>
      change Z = C at h
      subst Z
      exact ⟨⟨X, Y, i, p, w, c⟩, rfl⟩

private lemma fiber_identification {D W : Type*} [Category D] [Category W]
    {p : W ⥤ QuillenCategory A} {C : E} {F : D ⥤ W} [F.Faithful]
    (h : F ⋙ p = (Functor.const D).obj (⟨C⟩ : QuillenObject A))
    (ho : ∀ X : Fiber p (⟨C⟩ : QuillenObject A), ∃ I, F.obj I = X.val)
    (hm : ∀ {I J : D} (f : F.obj I ⟶ F.obj J), p.IsHomLift (𝟙 (⟨C⟩ : QuillenObject A)) f →
      ∃ g, F.map g = f) :
    FiberIdentification A p C F := by
  let G := Fiber.inducedFunctor h
  letI : G.Faithful := ⟨fun e => F.map_injective (congrArg Fiber.fiberInclusion.map e)⟩
  letI : G.Full := ⟨fun {I J} f => by
    let f' : F.obj I ⟶ F.obj J := Fiber.fiberInclusion.map f
    obtain ⟨g, hg⟩ := hm f' (show p.IsHomLift (𝟙 _) f' from f.property)
    exact ⟨g, Fiber.hom_ext hg⟩⟩
  letI : G.EssSurj := ⟨fun X => by
    obtain ⟨I, hI⟩ := ho X
    exact ⟨I, ⟨eqToIso (Subtype.ext hI)⟩⟩⟩
  exact ⟨h, { full := inferInstanceAs G.Full
              faithful := inferInstanceAs G.Faithful
              essSurj := inferInstanceAs G.EssSurj }⟩

theorem quotientFunctor_fiber (A : ExactStructure E) (C : E) :
    FiberIdentification A (quotientFunctor A) C (Fixed.toMarked A C) := by
  apply fiber_identification (CategoryTheory.Functor.ext (fun _ => rfl) (fun I J f => by
    simpa only [Functor.comp_map, Functor.const_obj_map, eqToHom_refl,
      Category.comp_id, Category.id_comp] using fixed_map_vertical f))
  · intro I
    exact marked_fixed_object I.val C (congrArg QuillenObject.obj I.property)
  · intro I J f hf
    exact vertical_from_fixed f (IsHomLift.eq_of_isHomLift (quotientFunctor A)
      (𝟙 (⟨C⟩ : QuillenObject A)) f).symm

private instance stabilizedFixedFaithful (A : ExactStructure E) (C : E) :
    (stabilizedFixedForget A C).Faithful where
  map_injective {X Y} f g := by
    induction f, g using Quotient.inductionOn₂ with
    | _ f g =>
      intro h
      exact Quotient.sound ((fixedRep_related_iff A f g).1 (Quotient.exact h))

private lemma stabilized_fixed_map_vertical {C : E} {X Y : StabilizedFixed A C}
    (f : X ⟶ Y) :
    (stabilizedFunctor A).map ((stabilizedFixedForget A C).map f) =
      𝟙 (⟨C⟩ : QuillenObject A) := by
  induction f using Quotient.inductionOn with
  | _ r => exact fixed_map_vertical r.leg

theorem stabilizedFunctor_fiber (A : ExactStructure E) (C : E) :
    FiberIdentification A (stabilizedFunctor A) C (stabilizedFixedForget A C) := by
  apply fiber_identification (CategoryTheory.Functor.ext (fun _ => rfl) (fun X Y f => by
    simpa only [Functor.comp_map, Functor.const_obj_map, eqToHom_refl,
      Category.comp_id, Category.id_comp] using stabilized_fixed_map_vertical f))
  · intro X
    obtain ⟨I, hI⟩ := marked_fixed_object X.val.interval C (congrArg QuillenObject.obj X.property)
    exact ⟨⟨X.val.denominator, I⟩, Action.Objects.ext rfl hI⟩
  · intro X Y f hf
    have h := (IsHomLift.eq_of_isHomLift (stabilizedFunctor A)
      (𝟙 (⟨C⟩ : QuillenObject A)) f).symm
    induction f using Quotient.inductionOn with
    | _ r =>
      obtain ⟨k, hk⟩ := vertical_from_fixed (I := Fixed.add r.summand X.interval)
        (J := Y.interval) r.leg h
      let s : Rep (Fixed.action A C) X Y := ⟨r.summand, r.base, k⟩
      exact ⟨represented s,
        congrArg (fun leg => represented ⟨r.summand, r.base, leg⟩) hk⟩

end KTheoryFoundations.IntervalProjection

namespace KTheoryFoundations.IntervalProjection

section BaseChange
open KTheoryFoundations.Specs
open Functor.IsPreFibered

variable {B W : Type*} [Category B] [Category W] (p : W ⥤ B)

private instance fiberCommaFaithful (C : B) : (strictFiberToComma p C).Faithful where
  map_injective h := Fiber.hom_ext (congrArg StructuredArrow.Hom.right h)

private instance fiberCommaFull (C : B) : (strictFiberToComma p C).Full where
  map_surjective {X Y} t := by
    have ht : p.IsHomLift (𝟙 C) t.right := IsHomLift.of_fac p _ _
      X.property Y.property (by
        have hw := StructuredArrow.w t
        change eqToHom X.property.symm ≫ p.map t.right = eqToHom Y.property.symm at hw
        rw [← Category.assoc, hw, eqToHom_trans, eqToHom_refl])
    exact ⟨⟨t.right, ht⟩, StructuredArrow.hom_ext _ _ rfl⟩

variable [p.IsFibered]

private def commaPullbackObj {C : B} (Z : StructuredArrow C p) : Fiber p C :=
  ⟨pullbackObj rfl Z.hom, pullbackObj_proj rfl Z.hom⟩

private def commaPullbackArrow {C : B} (Z : StructuredArrow C p) :
    (strictFiberToComma p C).obj (commaPullbackObj p Z) ⟶ Z :=
  StructuredArrow.homMk (pullbackMap rfl Z.hom) (by
    change eqToHom (commaPullbackObj p Z).property.symm ≫ p.map (pullbackMap rfl Z.hom) = Z.hom
    simpa only [eqToHom_refl, Category.comp_id] using
      (IsHomLift.fac p Z.hom (pullbackMap rfl Z.hom)).symm)

omit [p.IsFibered] in
private lemma comma_arrow_lifts {C : B} {X : Fiber p C} {Z : StructuredArrow C p}
    (t : (strictFiberToComma p C).obj X ⟶ Z) : p.IsHomLift Z.hom t.right := by
  apply IsHomLift.of_fac p Z.hom t.right X.property rfl
  rw [eqToHom_refl, Category.comp_id]
  exact (StructuredArrow.w t).symm

private def commaHomEquiv {C : B} (X : Fiber p C) (Z : StructuredArrow C p) :
    ((strictFiberToComma p C).obj X ⟶ Z) ≃ (X ⟶ commaPullbackObj p Z) where
  toFun t := by
    letI := comma_arrow_lifts p t
    exact ⟨IsCartesian.map p Z.hom (pullbackMap rfl Z.hom) t.right, inferInstance⟩
  invFun t := (strictFiberToComma p C).map t ≫ commaPullbackArrow p Z
  left_inv t := by
    letI := comma_arrow_lifts p t
    apply StructuredArrow.hom_ext
    exact IsCartesian.fac p Z.hom (pullbackMap rfl Z.hom) t.right
  right_inv t := by
    apply Fiber.hom_ext
    let s := (strictFiberToComma p C).map t ≫ commaPullbackArrow p Z
    letI := comma_arrow_lifts p s
    exact (IsCartesian.map_uniq p Z.hom (pullbackMap rfl Z.hom) s.right
      ((Fiber.fiberInclusion (p := p)).map t) rfl).symm

private lemma commaHomEquiv_natural {C : B} (X' X : Fiber p C) (Z : StructuredArrow C p)
    (f : X' ⟶ X) (g : (strictFiberToComma p C).obj X ⟶ Z) :
    commaHomEquiv p X' Z ((strictFiberToComma p C).map f ≫ g) =
      f ≫ commaHomEquiv p X Z g := by
  rw [← Equiv.eq_symm_apply]
  change _ = (strictFiberToComma p C).map (f ≫ commaHomEquiv p X Z g) ≫
    commaPullbackArrow p Z
  rw [Functor.map_comp, Category.assoc]
  exact congrArg ((strictFiberToComma p C).map f ≫ ·) ((commaHomEquiv p X Z).left_inv g).symm

/-- Pull a comma object back into the strict fiber of its source. -/
def commaPullback (C : B) : StructuredArrow C p ⥤ Fiber p C :=
  Adjunction.rightAdjointOfEquiv (commaHomEquiv p) (commaHomEquiv_natural p)

/-- The fiber inclusion is left adjoint to cartesian pullback. -/
def commaPullbackAdjunction (C : B) : strictFiberToComma p C ⊣ commaPullback p C :=
  Adjunction.adjunctionOfEquivRight (commaHomEquiv p) (commaHomEquiv_natural p)

private lemma commaPullbackCounit {C : B} (Z : StructuredArrow C p) :
    (commaPullbackAdjunction p C).counit.app Z = commaPullbackArrow p Z := by
  change (strictFiberToComma p C).map (𝟙 (commaPullbackObj p Z)) ≫
    commaPullbackArrow p Z = commaPullbackArrow p Z
  simp

instance commaPullback_counit_cartesian {C : B} (Z : StructuredArrow C p) :
    p.IsStronglyCartesian Z.hom ((commaPullbackAdjunction p C).counit.app Z).right := by
  rw [commaPullbackCounit]
  exact inferInstanceAs (p.IsStronglyCartesian Z.hom (pullbackMap rfl Z.hom))

/-- The cartesian change of base along a single arrow. -/
def baseChange {C D : B} (f : C ⟶ D) : Fiber p D ⥤ Fiber p C :=
  fiberBaseChange p (commaPullback p) f

omit [p.IsFibered] in
private lemma cartesian_codomain_cast {R S S' : B} {X Y : W} (e : S = S')
    (f : R ⟶ S) (a : X ⟶ Y) (h : p.IsStronglyCartesian (f ≫ eqToHom e) a) :
    p.IsStronglyCartesian f a := by
  subst S'
  simpa using h

private def precompositionComparison {C D : B} (f : C ⟶ D) :
    commaPullback p D ⋙ strictFiberToComma p D ⋙ StructuredArrow.map f ⋙ commaPullback p C ⟶
      StructuredArrow.map f ⋙ commaPullback p C :=
  whiskerRight (whiskerRight (commaPullbackAdjunction p D).counit (StructuredArrow.map f))
    (commaPullback p C)

private lemma precompositionComparison_isIso {C D : B} (f : C ⟶ D) (Z : StructuredArrow D p) :
    IsIso ((precompositionComparison p f).app Z) := by
  let α := (commaPullbackAdjunction p D).counit.app Z
  let t := (StructuredArrow.map f).map α
  let q := commaPullbackAdjunction p C
  let a := (q.counit.app ((StructuredArrow.map f).obj
    ((strictFiberToComma p D).obj ((commaPullback p D).obj Z)))).right
  let b := α.right
  let c := (q.counit.app ((StructuredArrow.map f).obj Z)).right
  haveI ha : p.IsStronglyCartesian f a := by
    let U := (StructuredArrow.map f).obj ((strictFiberToComma p D).obj ((commaPullback p D).obj Z))
    have hu := commaPullback_counit_cartesian p U
    change p.IsStronglyCartesian (f ≫ eqToHom ((commaPullback p D).obj Z).property.symm) a at hu
    exact cartesian_codomain_cast p ((commaPullback p D).obj Z).property.symm f a hu
  haveI hb : p.IsStronglyCartesian Z.hom b := commaPullback_counit_cartesian p Z
  haveI hc : p.IsStronglyCartesian (f ≫ Z.hom) c :=
    commaPullback_counit_cartesian p ((StructuredArrow.map f).obj Z)
  let h := (precompositionComparison p f).app Z
  let k := Fiber.fiberInclusion.map h
  have hk : k ≫ c = a ≫ b := congrArg StructuredArrow.Hom.right (q.counit.naturality t)
  let e := IsCartesian.domainUniqueUpToIso p (f ≫ Z.hom) c (a ≫ b)
  have eq : k = e.hom := IsCartesian.map_uniq p (f ≫ Z.hom) c (a ≫ b) k hk
  let v : _ ⟶ _ := Fiber.homMk p C e.inv
  exact ⟨⟨v, Fiber.hom_ext (by change k ≫ e.inv = _; rw [eq, e.hom_inv_id]; rfl),
      Fiber.hom_ext (by change e.inv ≫ k = _; rw [eq, e.inv_hom_id]; rfl)⟩⟩

/-- Precomposition on comma objects agrees with changing base on the strict fibers. -/
def commaBaseChangeIso {C D : B} (f : C ⟶ D) :
    StructuredArrow.map f ⋙ commaPullback p C ≅
      commaPullback p D ⋙ strictFiberToComma p D ⋙ StructuredArrow.map f ⋙ commaPullback p C := by
  letI : ∀ Z, IsIso ((precompositionComparison p f).app Z) := precompositionComparison_isIso p f
  letI := NatIso.isIso_of_isIso_app (precompositionComparison p f)
  exact (asIso (precompositionComparison p f)).symm

/-- The cartesian arrow from a changed-base object to the original object. -/
def baseChangeArrow {C D : B} (f : C ⟶ D) (X : Fiber p D) :
    ((baseChange p f).obj X).val ⟶ X.val :=
  ((commaPullbackAdjunction p C).counit.app
    ((StructuredArrow.map f).obj ((strictFiberToComma p D).obj X))).right

instance baseChangeArrow_cartesian {C D : B} (f : C ⟶ D) (X : Fiber p D) :
    p.IsStronglyCartesian f (baseChangeArrow p f X) := by
  have h := commaPullback_counit_cartesian p
    ((StructuredArrow.map f).obj ((strictFiberToComma p D).obj X))
  change p.IsStronglyCartesian (f ≫ eqToHom X.property.symm) (baseChangeArrow p f X) at h
  exact cartesian_codomain_cast p X.property.symm f _ h

private abbrev fiberMap {C : B} {X Y : Fiber p C} (t : X ⟶ Y) : X.val ⟶ Y.val :=
  Fiber.fiberInclusion.map t

@[reassoc]
theorem baseChangeArrow_natural {C D : B} (f : C ⟶ D) {X Y : Fiber p D} (t : X ⟶ Y) :
    fiberMap p ((baseChange p f).map t) ≫ baseChangeArrow p f Y =
      baseChangeArrow p f X ≫ fiberMap p t :=
  congrArg StructuredArrow.Hom.right ((commaPullbackAdjunction p C).counit.naturality
    ((strictFiberToComma p D ⋙ StructuredArrow.map f).map t))

private def cartesianFiberIso {C D : B} (f : C ⟶ D) {X Y : Fiber p C} {Z : W}
    (a : X.val ⟶ Z) (b : Y.val ⟶ Z) [p.IsCartesian f a] [p.IsCartesian f b] : X ≅ Y where
  hom := ⟨(IsCartesian.domainUniqueUpToIso p f b a).hom, inferInstance⟩
  inv := ⟨(IsCartesian.domainUniqueUpToIso p f b a).inv, inferInstance⟩
  hom_inv_id := Fiber.hom_ext (IsCartesian.domainUniqueUpToIso p f b a).hom_inv_id
  inv_hom_id := Fiber.hom_ext (IsCartesian.domainUniqueUpToIso p f b a).inv_hom_id

@[reassoc]
private lemma cartesianFiberIso_fac {C D : B} (f : C ⟶ D) {X Y : Fiber p C} {Z : W}
    (a : X.val ⟶ Z) (b : Y.val ⟶ Z) [p.IsCartesian f a] [p.IsCartesian f b] :
    fiberMap p (cartesianFiberIso p f a b).hom ≫ b = a :=
  IsCartesian.fac p f b a

/-- Iterated changes of base compare by the unique isomorphisms of cartesian lifts. -/
def baseChangeCompIso {C D F : B} (f : C ⟶ D) (g : D ⟶ F) :
    baseChange p (f ≫ g) ≅ baseChange p g ⋙ baseChange p f :=
  NatIso.ofComponents (fun X => cartesianFiberIso p (f ≫ g) (baseChangeArrow p (f ≫ g) X)
      (baseChangeArrow p f ((baseChange p g).obj X) ≫ baseChangeArrow p g X)) (by
    intro X Y t
    apply Fiber.hom_ext
    apply IsCartesian.ext p (f ≫ g)
      (baseChangeArrow p f ((baseChange p g).obj Y) ≫ baseChangeArrow p g Y)
    simp only [Functor.map_comp, Functor.comp_map, Category.assoc,
      cartesianFiberIso_fac, baseChangeArrow_natural, baseChangeArrow_natural_assoc]
    simpa only [Category.assoc] using (cartesianFiberIso_fac_assoc p (f ≫ g) (baseChangeArrow p (f ≫ g) X)
      (baseChangeArrow p f ((baseChange p g).obj X) ≫ baseChangeArrow p g X)
      (fiberMap p t)).symm)

@[reassoc]
theorem baseChangeCompIso_fac {C D F : B} (f : C ⟶ D) (g : D ⟶ F) (X : Fiber p F) :
    fiberMap p ((baseChangeCompIso p f g).hom.app X) ≫
        baseChangeArrow p f ((baseChange p g).obj X) ≫ baseChangeArrow p g X =
      baseChangeArrow p (f ≫ g) X :=
  cartesianFiberIso_fac p (f ≫ g) _ _

omit [p.IsFibered] in
private instance fiberIdentityCartesian {C : B} (X : Fiber p C) :
    p.IsCartesian (𝟙 C) (𝟙 X.val) := by
  letI : p.IsHomLift (𝟙 C) (𝟙 X.val) := IsHomLift.id X.property
  letI : p.IsStronglyCartesian (𝟙 C) (𝟙 X.val) := by
    apply IsStronglyCartesian.of_isIso
  infer_instance

private def baseChangeIdentityApp {C : B} (X : Fiber p C) : (baseChange p (𝟙 C)).obj X ≅ X :=
  cartesianFiberIso p (𝟙 C) (baseChangeArrow p (𝟙 C) X) (𝟙 X.val)

private lemma cartesianIdentityIso_fac {C : B} (X : Fiber p C) :
    fiberMap p (baseChangeIdentityApp p X).hom = baseChangeArrow p (𝟙 C) X := by
  unfold baseChangeIdentityApp
  simpa only [Category.comp_id] using
    (cartesianFiberIso_fac p (𝟙 C) (X := (baseChange p (𝟙 C)).obj X) (Y := X)
      (baseChangeArrow p (𝟙 C) X) (𝟙 X.val))

/-- Changing base along an identity is canonically isomorphic to the identity functor. -/
def baseChangeUnitIso (C : B) : baseChange p (𝟙 C) ≅ 𝟭 (Fiber p C) :=
  NatIso.ofComponents (baseChangeIdentityApp p) (by
    intro X Y t
    apply Fiber.hom_ext
    change fiberMap p ((baseChange p (𝟙 C)).map t) ≫ fiberMap p (baseChangeIdentityApp p Y).hom =
      fiberMap p (baseChangeIdentityApp p X).hom ≫ fiberMap p t
    calc
      _ = fiberMap p ((baseChange p (𝟙 C)).map t) ≫ baseChangeArrow p (𝟙 C) Y :=
        congrArg (fiberMap p ((baseChange p (𝟙 C)).map t) ≫ ·) (cartesianIdentityIso_fac p Y)
      _ = baseChangeArrow p (𝟙 C) X ≫ fiberMap p t := baseChangeArrow_natural p (𝟙 C) t
      _ = _ := congrArg (· ≫ fiberMap p t) (cartesianIdentityIso_fac p X).symm)

@[simp]
theorem baseChangeUnitIso_fac (C : B) (X : Fiber p C) :
    fiberMap p ((baseChangeUnitIso p C).hom.app X) = baseChangeArrow p (𝟙 C) X :=
  cartesianIdentityIso_fac p X

private lemma baseChangeArrow_cast {C D : B} {f g : C ⟶ D} (h : f = g) (X : Fiber p D) :
    fiberMap p (eqToHom (congrArg (fun a => (baseChange p a).obj X) h)) ≫ baseChangeArrow p g X =
      baseChangeArrow p f X := by
  subst g
  exact Category.id_comp _

theorem baseChange_assoc {C D F G : B} (f : C ⟶ D) (g : D ⟶ F) (h : F ⟶ G) (X : Fiber p G) :
    (baseChangeCompIso p (f ≫ g) h).hom.app X ≫
      (baseChangeCompIso p f g).hom.app ((baseChange p h).obj X) =
    eqToHom (congrArg (fun a => (baseChange p a).obj X) (Category.assoc f g h)) ≫
      (baseChangeCompIso p f (g ≫ h)).hom.app X ≫
      (baseChange p f).map ((baseChangeCompIso p g h).hom.app X) := by
  apply Fiber.hom_ext
  apply IsCartesian.ext p (f ≫ g ≫ h)
    (baseChangeArrow p f ((baseChange p g).obj ((baseChange p h).obj X)) ≫
      baseChangeArrow p g ((baseChange p h).obj X) ≫ baseChangeArrow p h X)
  simp only [Functor.map_comp, Category.assoc, baseChangeCompIso_fac, baseChangeCompIso_fac_assoc]
  erw [baseChangeArrow_natural_assoc p f ((baseChangeCompIso p g h).hom.app X),
    baseChangeCompIso_fac p g h X, baseChangeCompIso_fac p f (g ≫ h) X]
  exact (baseChangeArrow_cast p (Category.assoc f g h) X).symm

theorem baseChange_id_comp {C D : B} (f : C ⟶ D) (X : Fiber p D) :
    (baseChangeCompIso p (𝟙 C) f).hom.app X ≫
      (baseChangeUnitIso p C).hom.app ((baseChange p f).obj X) =
    eqToHom (congrArg (fun a => (baseChange p a).obj X) (Category.id_comp f)) := by
  apply Fiber.hom_ext
  apply IsCartesian.ext p f (baseChangeArrow p f X)
  simp only [Functor.map_comp, Category.assoc, baseChangeUnitIso_fac, baseChangeCompIso_fac]
  exact (baseChangeArrow_cast p (Category.id_comp f) X).symm

theorem baseChange_comp_id {C D : B} (f : C ⟶ D) (X : Fiber p D) :
    (baseChangeCompIso p f (𝟙 D)).hom.app X ≫
      (baseChange p f).map ((baseChangeUnitIso p D).hom.app X) =
    eqToHom (congrArg (fun a => (baseChange p a).obj X) (Category.comp_id f)) := by
  apply Fiber.hom_ext
  apply IsCartesian.ext p f (baseChangeArrow p f X)
  simp only [Functor.map_comp, Category.assoc]
  erw [baseChangeArrow_natural p f ((baseChangeUnitIso p D).hom.app X),
    baseChangeUnitIso_fac p D X, baseChangeCompIso_fac p f (𝟙 D) X]
  exact (baseChangeArrow_cast p (Category.comp_id f) X).symm

theorem intervalBaseChange : Specs.IntervalProjection.IntervalBaseChange := by
  intro B W _ _ p hp
  letI := hp
  exact ⟨commaPullback p, commaPullbackAdjunction p, (fun _ Z => commaPullback_counit_cartesian p Z),
    fun C => ⟨(asIso (commaPullbackAdjunction p C).unit).symm⟩,
    (fun f => ⟨commaBaseChangeIso p f⟩),
    ⟨baseChangeUnitIso p, (fun f g => baseChangeCompIso p f g),
      (fun f X => baseChange_id_comp p f X), (fun f X => baseChange_comp_id p f X),
      (fun f g h X => baseChange_assoc p f g h X)⟩⟩

end BaseChange

open Specs.IntervalProjection Specs.MarkedIntervals

theorem intervalFibration : Specs.IntervalProjection.IntervalFibration.{u,v} := by
  intro E _ _ _ A
  have hq := quotientFunctor_isFibered A
  have hp := stabilizedFunctor_isFibered A
  exact ⟨quotientFunctor A, stabilizedFunctor A, quotientFunctor_projects A,
    stabilizedFunctor_stabilizes A, liftsSpans A,
    hq, hp, fun C => ⟨quotientFunctor_fiber A C, stabilizedFunctor_fiber A C⟩,
    intervalBaseChange _ hq, intervalBaseChange _ hp⟩

end KTheoryFoundations.IntervalProjection
