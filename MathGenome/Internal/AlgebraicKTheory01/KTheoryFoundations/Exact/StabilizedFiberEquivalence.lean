import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Exact.StabilizedFiberEquivalence
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.SecondStabilization
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.StabilizedFiberCombining
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.CocartesianFiberComparison
import Batteries.Tactic.OpenPrivate

/-! Split extensions and cartesian base change in the stabilized interval fibers. -/

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

universe u

noncomputable section

namespace KTheoryFoundations.StabilizedFiberEquivalence

open Specs.C07 Specs.MarkedIntervals Specs.StabilizedFiber
open Action.Stabilized
open StabilizedFiberCombining (splitExtensions)
open CocartesianFiberComparison
  (cartesianLiftIso homotopyInverse_cancel_before homotopyInverse_cancel_after)

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts
set_option backward.isDefEq.respectTransparency false

section BaseChangeReduction

open KTheoryFoundations.Specs Specs.IntervalProjection
open QuillenCategory (ofSpan spanOfPullback comp_of_pullback epiSpan)
open P202Specs.Topology (HasHomotopyInverse)
open P202.Topology (homotopyInverse_comp homotopyInverse_of_homotopic)
open private classifyingMap classifyingMap_comp
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization

variable {E : Type u} [SmallCategory E] [Preadditive E] [HasFiniteBiproducts E]
variable {A : ExactStructure E}

private def monoSpan {C D : E} {i : C ⟶ D} (hi : A.AdmissibleMono i) :
    QuillenCategory.Span A C D :=
  ⟨C, 𝟙 C, i, A.admissibleEpi_id _, hi⟩

private def alphaSpan (h : Specs.ExtensionBase.IsSplit A) (C : E) :
    QuillenCategory.Span A (0 : E) C :=
  ⟨0, 𝟙 _, 0, A.admissibleEpi_id _,
    ⟨C, 𝟙 C, (Specs.ExtensionBase.unit h C).fixed.zero,
      (Specs.ExtensionBase.unit h C).fixed.conflation⟩⟩

private theorem toZero_admissible (h : Specs.ExtensionBase.IsSplit A) (C : E) :
    A.AdmissibleEpi (0 : C ⟶ (0 : E)) := by
  let S := ShortComplex.mk (𝟙 C) (0 : C ⟶ (0 : E)) (by simp)
  exact ⟨C, 𝟙 C, S.zero, (h S).mpr ⟨ShortComplex.Splitting.ofIsIsoOfIsZero S
    (show IsIso (𝟙 C) from inferInstance) (isZero_zero E)⟩⟩

private theorem alpha_comp_mono (h : Specs.ExtensionBase.IsSplit A)
    {C D : E} {i : C ⟶ D} (hi : A.AdmissibleMono i) :
    alpha h C ≫ ofSpan (X := ⟨C⟩) (Y := ⟨D⟩) (monoSpan hi) = alpha h D := by
  change ofSpan (X := ⟨0⟩) (Y := ⟨C⟩) (alphaSpan h C) ≫
    ofSpan (X := ⟨C⟩) (Y := ⟨D⟩) (monoSpan hi) =
      ofSpan (X := ⟨0⟩) (Y := ⟨D⟩) (alphaSpan h D)
  rw [comp_of_pullback (alphaSpan h C) (monoSpan hi) (IsPullback.of_id_fst (f := (0 : (0 : E) ⟶ C)))]
  exact QuillenCategory.ofSpan_eq_iff.mpr ⟨Iso.refl _, by simp [spanOfPullback, alphaSpan],
    by simp [spanOfPullback, alphaSpan, monoSpan]⟩

private theorem beta_comp_epi (h : Specs.ExtensionBase.IsSplit A)
    {C D : E} {e : D ⟶ C} (he : A.AdmissibleEpi e) :
    beta h C ≫ ofSpan (X := ⟨C⟩) (Y := ⟨D⟩) (epiSpan he) = beta h D := by
  change ofSpan (X := ⟨0⟩) (Y := ⟨C⟩) (epiSpan (toZero_admissible h C)) ≫
    ofSpan (X := ⟨C⟩) (Y := ⟨D⟩) (epiSpan he) =
      ofSpan (X := ⟨0⟩) (Y := ⟨D⟩) (epiSpan (toZero_admissible h D))
  rw [comp_of_pullback (epiSpan (toZero_admissible h C)) (epiSpan he) (IsPullback.of_id_snd (f := e))]
  exact QuillenCategory.ofSpan_eq_iff.mpr ⟨Iso.refl _, by simp [spanOfPullback, epiSpan],
    by simp [spanOfPullback, epiSpan]⟩

private theorem span_factors {C D : QuillenObject A} (S : QuillenCategory.Span A C.obj D.obj) :
    ofSpan (X := C) (Y := ⟨S.apex⟩) (epiSpan (A := A) (show A.AdmissibleEpi S.l from S.wl)) ≫
      ofSpan (X := ⟨S.apex⟩) (Y := D) (monoSpan (A := A) (show A.AdmissibleMono S.r from S.wr)) = ofSpan S := by
  rw [comp_of_pullback (epiSpan (A := A) (show A.AdmissibleEpi S.l from S.wl)) (monoSpan (A := A) (show A.AdmissibleMono S.r from S.wr)) (IsPullback.of_id_fst (f := 𝟙 S.apex))]
  exact QuillenCategory.ofSpan_eq_iff.mpr ⟨Iso.refl _, by simp [spanOfPullback, epiSpan],
    by simp [spanOfPullback, monoSpan]⟩

/-- Every change of base follows from the two types of spans out of zero. -/
theorem allBaseChange_of_zero (h : Specs.ExtensionBase.IsSplit A)
    (p : StabilizedMarked A ⥤ QuillenObject A)
    (R : ∀ C : QuillenObject A, StructuredArrow C p ⥤ p.Fiber C)
    (hR : CoherentBaseChange p R)
    (hα : ∀ C, HasHomotopyInverse (classifyingMap (fiberBaseChange p R (alpha h C))))
    (hβ : ∀ C, HasHomotopyInverse (classifyingMap (fiberBaseChange p R (beta h C))))
    {C D : QuillenObject A} (f : C ⟶ D) :
    HasHomotopyInverse (classifyingMap (fiberBaseChange p R f)) := by
  obtain ⟨_, comp, _⟩ := hR
  have mono {X Y : E} {i : X ⟶ Y} (hi : A.AdmissibleMono i) :
      HasHomotopyInverse (classifyingMap
        (fiberBaseChange p R (ofSpan (X := ⟨X⟩) (Y := ⟨Y⟩) (monoSpan hi)))) := by
    let k := ofSpan (X := ⟨X⟩) (Y := ⟨Y⟩) (monoSpan hi)
    have H : (classifyingMap (fiberBaseChange p R k ⋙ fiberBaseChange p R (alpha h X))).Homotopic
        (classifyingMap (fiberBaseChange p R (alpha h X ≫ k))) :=
      Topology.classifyingNatTrans (comp (alpha h X) k).inv
    rw [alpha_comp_mono h hi, classifyingMap_comp] at H
    exact homotopyInverse_cancel_after _ _ (hα X) (homotopyInverse_of_homotopic H (hα Y))
  have epi {X Y : E} {e : Y ⟶ X} (he : A.AdmissibleEpi e) :
      HasHomotopyInverse (classifyingMap
        (fiberBaseChange p R (ofSpan (X := ⟨X⟩) (Y := ⟨Y⟩) (epiSpan he)))) := by
    let k := ofSpan (X := ⟨X⟩) (Y := ⟨Y⟩) (epiSpan he)
    have H : (classifyingMap (fiberBaseChange p R k ⋙ fiberBaseChange p R (beta h X))).Homotopic
        (classifyingMap (fiberBaseChange p R (beta h X ≫ k))) :=
      Topology.classifyingNatTrans (comp (beta h X) k).inv
    rw [beta_comp_epi h he, classifyingMap_comp] at H
    exact homotopyInverse_cancel_after _ _ (hβ X) (homotopyInverse_of_homotopic H (hβ Y))
  obtain ⟨S, rfl⟩ := QuillenCategory.exists_span f
  cases C with | mk C =>
  cases D with | mk D =>
  have hl : A.AdmissibleEpi S.l := S.wl
  have hr : A.AdmissibleMono S.r := S.wr
  let a := ofSpan (X := ⟨C⟩) (Y := ⟨S.apex⟩) (epiSpan hl)
  let b := ofSpan (X := ⟨S.apex⟩) (Y := ⟨D⟩) (monoSpan hr)
  have H : (classifyingMap (fiberBaseChange p R (a ≫ b))).Homotopic
      (classifyingMap (fiberBaseChange p R b ⋙ fiberBaseChange p R a)) :=
    Topology.classifyingNatTrans (comp a b).hom
  rw [show a ≫ b = ofSpan S from span_factors S, classifyingMap_comp] at H
  exact homotopyInverse_of_homotopic H (homotopyInverse_comp _ _ (mono hr) (epi hl))

end BaseChangeReduction

section ZeroPullbacks

open KTheoryFoundations.Specs IntervalProjection
open private nesting_of_pullback right left nesting nest_ext comp_zeroLift
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.StabilizedIntervalProjection
open private middleIso middle_comp middle_id middle_assoc middle_action_map
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.StabilizedExtensionBase

variable {E : Type u} [SmallCategory E] [Preadditive E] [HasFiniteBiproducts E]
variable {A : ExactStructure E} (h : ExtensionBase.IsSplit A)

private abbrev splitAt (C P : E) : Fixed A C :=
  Fixed.add P (ExtensionBase.unit h C).fixed

private def alphaMiddle (P C : E) : P ⊞ (0 : E) ⟶ P ⊞ C :=
  biprod.fst ≫ biprod.inl

private def betaMiddle (P C : E) : ((C ⊞ P) ⊞ (0 : E)) ≅ P ⊞ C :=
  rightUnit _ ≪≫ biprod.braiding C P

private theorem alpha_pullback_square (P C : E) :
    IsPullback (alphaMiddle P C) (0 : P ⊞ (0 : E) ⟶ (0 : E))
      (biprod.snd : P ⊞ C ⟶ C) (0 : (0 : E) ⟶ C) := by
  apply IsPullback.mk'
  · simp [alphaMiddle]
  · intro Z a b hab _
    apply biprod.hom_ext
    · simpa [alphaMiddle] using congrArg (· ≫ (biprod.fst : P ⊞ C ⟶ P)) hab
    · exact (isZero_zero E).eq_of_tgt _ _
  · intro Z f g w
    have h₂ : f ≫ (biprod.snd : P ⊞ C ⟶ C) = 0 := by simpa using w
    refine ⟨f ≫ biprod.fst ≫ biprod.inl, ?_, (isZero_zero E).eq_of_tgt _ _⟩
    apply biprod.hom_ext
    · simp [alphaMiddle]
    · simp [alphaMiddle, h₂]

private theorem alpha_marked_exists (P C : E) :
    ∃ f : (splitAt h 0 P).marked ⟶ (splitAt h C P).marked,
      right f = alphaMiddle P C ∧ PullbackLift A f (alphaSpan h C) := by
  refine nesting_of_pullback (I := (splitAt h 0 P).marked) (J := (splitAt h C P).marked)
    (alphaSpan h C) (a := alphaMiddle P C) (d := (0 : P ⊞ (0 : E) ⟶ (0 : E))) ?_ ?_
  · change IsPullback (alphaMiddle P C) (0 : P ⊞ (0 : E) ⟶ (0 : E))
      (biprod.snd ≫ 𝟙 C) (0 : (0 : E) ⟶ C)
    simpa only [Category.comp_id] using alpha_pullback_square P C
  · exact (isZero_zero E).eq_of_tgt _ _

private theorem beta_marked_exists (P C : E) :
    ∃ f : (splitAt h 0 (C ⊞ P)).marked ⟶ (splitAt h C P).marked,
      right f = (betaMiddle P C).hom ∧
        PullbackLift A f (QuillenCategory.epiSpan (toZero_admissible h C)) := by
  apply nesting_of_pullback (QuillenCategory.epiSpan (toZero_admissible h C))
    (d := (betaMiddle P C).hom ≫ (biprod.snd : P ⊞ C ⟶ C))
  · change IsPullback _ _ (biprod.snd ≫ 𝟙 C) (𝟙 C)
    simp only [Category.comp_id]
    exact IsPullback.of_horiz_isIso ⟨by simp⟩
  · exact (isZero_zero E).eq_of_tgt _ _

private def alphaMarked (P C : E) : (splitAt h 0 P).marked ⟶ (splitAt h C P).marked :=
  (alpha_marked_exists h P C).choose

private def betaMarked (P C : E) : (splitAt h 0 (C ⊞ P)).marked ⟶ (splitAt h C P).marked :=
  (beta_marked_exists h P C).choose

@[simp] private theorem right_alphaMarked (P C : E) :
    right (alphaMarked h P C) = alphaMiddle P C :=
  (alpha_marked_exists h P C).choose_spec.1

@[simp] private theorem right_betaMarked (P C : E) :
    right (betaMarked h P C) = (betaMiddle P C).hom :=
  (beta_marked_exists h P C).choose_spec.1

/-- The lift of the zero inclusion on a split extension keeps the denominator
and pulls back the middle term to the numerator. -/
theorem alpha_zeroLift_cartesian (L P C : E) :
    (stabilizedFunctor A).IsStronglyCartesian (alpha h C)
      (zeroLift A L (alphaMarked h P C)) := by
  have hf := (alpha_marked_exists h P C).choose_spec.2
  have hc := ((liftsSpans A).2 _ _ hf).2 L
  rw [stabilizedFunctor_map_zeroLift, quotientFunctor_map_of_pullback hf] at hc
  exact hc

/-- The lift of the reverse zero deflation on a split extension keeps the
entire old middle term, expressed with the numerator translated by C. -/
theorem beta_zeroLift_cartesian (L P C : E) :
    (stabilizedFunctor A).IsStronglyCartesian (beta h C)
      (zeroLift A L (betaMarked h P C)) := by
  have hf := (beta_marked_exists h P C).choose_spec.2
  have hc := ((liftsSpans A).2 _ _ hf).2 L
  rw [stabilizedFunctor_map_zeroLift, quotientFunctor_map_of_pullback hf] at hc
  exact hc

private theorem marked_ext_of_right {I J : Marked A} {f g : I ⟶ J}
    (hr : right f = right g) : f = g := by
  apply nest_ext _ hr
  have hm : Mono I.complex.f := A.mono_of_admissibleMono (A.admissibleMono_f I.conflation)
  have hn : Mono (right f) := A.mono_of_admissibleMono f.hom.rightLeg.property
  apply (cancel_mono (I.complex.f ≫ right f)).mp
  change left f ≫ I.complex.f ≫ right f = left g ≫ I.complex.f ≫ right f
  exact (nesting f).trans ((congrArg (fun k => left g ≫ I.complex.f ≫ k) hr).trans (nesting g)).symm

private theorem zeroLift_comp_rep {I J : Marked A} {L : E} {Y : StabilizedMarked A}
    (f : I ⟶ J) (r : Rep (markedAction A) ⟨L, J⟩ Y) :
    zeroLift A L f ≫ represented r =
      represented (X := ⟨L, I⟩) ⟨r.summand, r.base,
        (markedAction A).map (Iso.refl r.summand) f ≫ r.leg⟩ := by
  let a := markedAction A
  let s : Rep a ⟨L, I⟩ Y :=
    ⟨r.summand, r.base, a.map (Iso.refl r.summand) f ≫ r.leg⟩
  change represented (⟨0, leftUnit L, (a.unit I).hom ≫ f⟩ :
      Rep a ⟨L, I⟩ ⟨L, J⟩) ≫ represented r = represented s
  rw [represented_comp]
  have he : compRep (⟨0, leftUnit L, (a.unit I).hom ≫ f⟩ :
      Rep a ⟨L, I⟩ ⟨L, J⟩) r = compRep (idRep ⟨L, I⟩) s := by
    change Rep.mk (a := a) (X := ⟨L, I⟩) (Y := Y) (r.summand ⊞ 0) _ _ =
      Rep.mk (r.summand ⊞ 0) _ _
    congr 1
    change (a.assoc r.summand 0 I).hom ≫
        a.map (Iso.refl r.summand) ((a.unit I).hom ≫ f) ≫ r.leg =
      (a.assoc r.summand 0 I).hom ≫
        a.map (Iso.refl r.summand) (a.unit I).hom ≫ a.map (Iso.refl r.summand) f ≫ r.leg
    have hm : a.map (Iso.refl r.summand) ((a.unit I).hom ≫ f) =
        a.map (Iso.refl r.summand) (a.unit I).hom ≫ a.map (Iso.refl r.summand) f :=
      (a.translate r.summand).map_comp _ _
    rw [hm, Category.assoc]
  rw [he, ← represented_comp, represented_id, Category.id_comp]

private theorem right_fixedRepToMarked (C : E) {X Y : Fractions E} (r : Slots.Rep X Y) :
    right (fixedRepToMarked A (splitRepresentative h C r)).leg =
      (biprod.associator r.summand (X.obj true) C).inv ≫
        biprod.map (r.leg true).hom (𝟙 C) := by
  let I := (ExtensionBase.unit h C).fixed
  let e := (Fixed.action A C).assoc r.summand (X.obj true) I
  have he := middle_comp e.inv e.hom
  rw [Iso.inv_hom_id, middle_id] at he
  have he' : middleIso e.inv = (biprod.associator r.summand (X.obj true) C).symm := by
    calc
      middleIso e.inv = (middleIso e.inv ≪≫ middleIso e.hom) ≪≫ (middleIso e.hom).symm := by simp
      _ = _ := by rw [← he, Iso.refl_trans]; rfl
  change (middleIso (e.inv ≫ (Fixed.action A C).map (r.leg true) (𝟙 I))).hom = _
  rw [middle_comp, middle_action_map, middle_id, he']
  rfl

private theorem alpha_middle_square {T P Q : E} (C : E) (e : T ⊞ P ≅ Q) :
    (biprod.associator T P (0 : E)).inv ≫ biprod.map e.hom (𝟙 (0 : E)) ≫ alphaMiddle Q C =
      biprod.map (𝟙 T) (alphaMiddle P C) ≫
        (biprod.associator T P C).inv ≫ biprod.map e.hom (𝟙 C) := by
  apply biprod.hom_ext <;>
    simp [alphaMiddle, Category.assoc, Specs.C07.comp_lift, reassoc_of% Specs.C07.comp_lift]

private theorem swapHom_eq_lift (T C P : E) :
    swapHom T C P =
      biprod.lift (biprod.snd ≫ biprod.fst)
        (biprod.lift biprod.fst (biprod.snd ≫ biprod.snd)) := by
  apply biprod.hom_ext'
  · apply biprod.hom_ext <;> simp [swapHom, Specs.C07.comp_lift]
  · apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp [swapHom, Specs.C07.comp_lift]

private theorem beta_middle_square {T P Q : E} (C : E) (e : T ⊞ P ≅ Q) :
    (biprod.associator T (C ⊞ P) (0 : E)).inv ≫
      biprod.map ((swapSummands T C P).hom ≫ biprod.map (𝟙 C) e.hom) (𝟙 (0 : E)) ≫
      (betaMiddle Q C).hom =
    biprod.map (𝟙 T) (betaMiddle P C).hom ≫
        (biprod.associator T P C).inv ≫ biprod.map e.hom (𝟙 C) := by
  apply biprod.hom_ext <;>
    simp [betaMiddle, swapSummands, swapHom_eq_lift, biprod.braiding, Category.assoc,
      Specs.C07.comp_lift, reassoc_of% Specs.C07.comp_lift]

private theorem alpha_marked_square (C : E) {X Y : Fractions E} (r : Slots.Rep X Y) :
    (fixedRepToMarked A (splitRepresentative h 0 r)).leg ≫ alphaMarked h (Y.obj true) C =
      (markedAction A).map (Iso.refl r.summand) (alphaMarked h (X.obj true) C) ≫
        (fixedRepToMarked A (splitRepresentative h C r)).leg := by
  apply marked_ext_of_right
  change right (fixedRepToMarked A (splitRepresentative h 0 r)).leg ≫
      right (alphaMarked h (Y.obj true) C) =
    biprod.map (𝟙 r.summand) (right (alphaMarked h (X.obj true) C)) ≫
      right (fixedRepToMarked A (splitRepresentative h C r)).leg
  simp only [right_fixedRepToMarked, right_alphaMarked]
  change ((biprod.associator r.summand (X.obj true) (0 : E)).inv ≫
      biprod.map (r.leg true).hom (𝟙 (0 : E))) ≫ alphaMiddle (Y.obj true) C =
    biprod.map (𝟙 r.summand) (alphaMiddle (X.obj true) C) ≫
      (biprod.associator r.summand (X.obj true) C).inv ≫ biprod.map (r.leg true).hom (𝟙 C)
  rw [Category.assoc]
  exact alpha_middle_square C (r.leg true)

private theorem beta_marked_square (C : E) {X Y : Fractions E} (r : Slots.Rep X Y) :
    (fixedRepToMarked A (splitRepresentative h 0 (translateRep C id r))).leg ≫
        betaMarked h (Y.obj true) C =
      (markedAction A).map (Iso.refl r.summand) (betaMarked h (X.obj true) C) ≫
        (fixedRepToMarked A (splitRepresentative h C r)).leg := by
  apply marked_ext_of_right
  change right (fixedRepToMarked A (splitRepresentative h 0 (translateRep C id r))).leg ≫
      right (betaMarked h (Y.obj true) C) =
    biprod.map (𝟙 r.summand) (right (betaMarked h (X.obj true) C)) ≫
      right (fixedRepToMarked A (splitRepresentative h C r)).leg
  simp only [right_fixedRepToMarked, right_betaMarked]
  change ((biprod.associator r.summand (C ⊞ X.obj true) (0 : E)).inv ≫
      biprod.map ((swapSummands r.summand C (X.obj true)).hom ≫
        biprod.map (𝟙 C) (r.leg true).hom) (𝟙 (0 : E))) ≫ (betaMiddle (Y.obj true) C).hom =
    biprod.map (𝟙 r.summand) (betaMiddle (X.obj true) C).hom ≫
      (biprod.associator r.summand (X.obj true) C).inv ≫ biprod.map (r.leg true).hom (𝟙 C)
  rw [Category.assoc]
  exact beta_middle_square C (r.leg true)

/-- Pullback over the zero inflation is compatible with every represented
arrow of the stabilized split-extension functor. -/
def alphaLift (C : E) :
    splitExtensions h 0 ⋙ stabilizedFixedForget A 0 ⟶
      splitExtensions h C ⋙ stabilizedFixedForget A C where
  app X := zeroLift A (X.obj false) (alphaMarked h (X.obj true) C)
  naturality {X Y} f := by
    induction f using Quotient.inductionOn with
    | _ r =>
      change (represented (fixedRepToMarked A (splitRepresentative h 0 r))) ≫
          zeroLift A (Y.obj false) (alphaMarked h (Y.obj true) C) =
        zeroLift A (X.obj false) (alphaMarked h (X.obj true) C) ≫
          (represented (fixedRepToMarked A (splitRepresentative h C r)))
      erw [comp_zeroLift, zeroLift_comp_rep]
      exact congrArg (fun leg => represented (X := ⟨X.obj false, (splitAt h 0 (X.obj true)).marked⟩)
        (Y := ⟨Y.obj false, (splitAt h C (Y.obj true)).marked⟩) ⟨r.summand, r.leg false, leg⟩)
        (alpha_marked_square h C r)

/-- Pullback over the reversed zero deflation is compatible with numerator
translation on every represented arrow. -/
def betaLift (C : E) :
    secondTranslation C ⋙ splitExtensions h 0 ⋙ stabilizedFixedForget A 0 ⟶
      splitExtensions h C ⋙ stabilizedFixedForget A C where
  app X := zeroLift A (X.obj false) (betaMarked h (X.obj true) C)
  naturality {X Y} f := by
    induction f using Quotient.inductionOn with
    | _ r =>
      change (represented (fixedRepToMarked A (splitRepresentative h 0 (translateRep C id r)))) ≫
          zeroLift A (Y.obj false) (betaMarked h (Y.obj true) C) =
        zeroLift A (X.obj false) (betaMarked h (X.obj true) C) ≫
          (represented (fixedRepToMarked A (splitRepresentative h C r)))
      erw [comp_zeroLift, zeroLift_comp_rep]
      exact congrArg (fun leg => represented (X := ⟨X.obj false, (splitAt h 0 (C ⊞ X.obj true)).marked⟩)
        (Y := ⟨Y.obj false, (splitAt h C (Y.obj true)).marked⟩) ⟨r.summand, r.leg false, leg⟩)
        (beta_marked_square h C r)

end ZeroPullbacks

section StrictFiberComparison

open KTheoryFoundations.Specs Functor
open P202Specs.Topology (HasHomotopyInverse)
open P202.Topology (homotopyInverse_comp homotopyInverse_of_homotopic)
open private quotient_eq stabilized_map_rep from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.StabilizedIntervalProjection
open private classifyingMap classifyingMap_comp from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization

variable {E : Type u} [SmallCategory E] [Preadditive E] [HasFiniteBiproducts E]
variable {A : ExactStructure E}

open private orbit_unique from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.StabilizedFiberCombining

private theorem splitExtensions_unique (h : ExtensionBase.IsSplit A) (C : E)
    (F : Fractions E ⥤ StabilizedFixed A C) (hF : IsSplitExtensionFunctor h C F) :
    F = splitExtensions h C :=
  orbit_unique (Fixed.action A C) (ExtensionBase.unit h C).fixed F hF

private theorem stabilized_eq {p : StabilizedMarked A ⥤ QuillenObject A}
    (hp : IntervalProjection.Stabilizes A (IntervalProjection.quotientFunctor A) p) :
    p = IntervalProjection.stabilizedFunctor A := by
  obtain ⟨ha, hb, hm⟩ := hp
  apply Functor.hext ha
  intro X Y f
  induction f using Quotient.inductionOn with
  | _ r =>
    have h := hm r
    have hh : eqToHom (ha X).symm ≫ p.map (represented r) ≫ eqToHom (ha Y) =
        (IntervalProjection.quotientFunctor A).map r.leg := by
      refine h.trans ?_
      change 𝟙 _ ≫ (IntervalProjection.quotientFunctor A).map r.leg = _
      exact Category.id_comp _
    exact ((conj_eqToHom_iff_heq _ _ (ha X).symm (ha Y).symm).1
      (hh.trans (stabilized_map_rep r).symm).symm).symm

variable
  (j : ∀ C : E, stabilizedFixedForget A C ⋙ IntervalProjection.stabilizedFunctor A =
    (Functor.const (StabilizedFixed A C)).obj (⟨C⟩ : QuillenObject A))
  (R : ∀ C : QuillenObject A,
    StructuredArrow C (IntervalProjection.stabilizedFunctor A) ⥤
      (IntervalProjection.stabilizedFunctor A).Fiber C)
  (adj : ∀ C, strictFiberToComma (IntervalProjection.stabilizedFunctor A) C ⊣ R C)
  (hR : ∀ (C : QuillenObject A) (Z : StructuredArrow C (IntervalProjection.stabilizedFunctor A)),
    (IntervalProjection.stabilizedFunctor A).IsStronglyCartesian Z.hom ((adj C).counit.app Z).right)
  (h : ExtensionBase.IsSplit A) (C : E)

set_option maxHeartbeats 800000 in
include hR in
/-- The alpha comparison takes values in the strict fiber over zero. -/
def alphaBaseChangeIso :
    (splitExtensions h C ⋙ Fiber.inducedFunctor (j C) ⋙
      fiberBaseChange (IntervalProjection.stabilizedFunctor A) R (alpha h C)) ≅
    (splitExtensions h 0 ⋙ Fiber.inducedFunctor (j 0)) :=
  (cartesianLiftIso (F := splitExtensions h 0 ⋙ Fiber.inducedFunctor (j 0))
    (G := splitExtensions h C ⋙ Fiber.inducedFunctor (j C))
    (alpha h C) R adj hR (alphaLift h C)
    (fun X => alpha_zeroLift_cartesian h (X.obj false) (X.obj true) C)).symm

set_option maxHeartbeats 800000 in
include hR in
/-- The beta comparison identifies base change with adding the quotient to
the numerator in the strict fiber over zero. -/
def betaBaseChangeIso :
    (splitExtensions h C ⋙ Fiber.inducedFunctor (j C) ⋙
      fiberBaseChange (IntervalProjection.stabilizedFunctor A) R (beta h C)) ≅
    (secondTranslation C ⋙ splitExtensions h 0 ⋙ Fiber.inducedFunctor (j 0)) :=
  (cartesianLiftIso (F := secondTranslation C ⋙ splitExtensions h 0 ⋙ Fiber.inducedFunctor (j 0))
    (G := splitExtensions h C ⋙ Fiber.inducedFunctor (j C))
    (beta h C) R adj hR (betaLift h C)
    (fun X => beta_zeroLift_cartesian h (X.obj false) (X.obj true) C)).symm

/-- The arbitrary base-change equivalences reduce to the split comparison.
The two natural isomorphisms over zero are constructed without that comparison. -/
theorem baseChangeEquivalences_of_splitComparison (hs : SplitComparison.{u}) :
    BaseChangeEquivalences.{u} := by
  intro E _ _ _ A h q p hq hp
  cases quotient_eq hq
  cases stabilized_eq hp
  intro j hj R adj hR hc
  let p := IntervalProjection.stabilizedFunctor A
  refine ⟨?_, ?_⟩
  · intro F hF C
    have eq : F = splitExtensions h := funext fun D => splitExtensions_unique h D (F D) (hF D)
    subst F
    exact ⟨⟨alphaBaseChangeIso j R adj hR h C⟩, ⟨betaBaseChangeIso j R adj hR h C⟩⟩
  let F (C : E) := splitExtensions h C ⋙ Fiber.inducedFunctor (j C)
  have hF (C : E) : HasHomotopyInverse (classifyingMap (F C)) := by
    obtain ⟨G, hg, hG⟩ := hs A h C
    cases splitExtensions_unique h C G hg
    have := hj C
    have H := Topology.classifyingEquivalence (Fiber.inducedFunctor (j C)).asEquivalence
    rw [show F C = splitExtensions h C ⋙ Fiber.inducedFunctor (j C) by rfl, classifyingMap_comp]
    exact homotopyInverse_comp _ _ hG H
  have hα (C : E) : HasHomotopyInverse (classifyingMap (fiberBaseChange p R (alpha h C))) := by
    have H : (classifyingMap (F C ⋙ fiberBaseChange p R (alpha h C))).Homotopic
        (classifyingMap (F 0)) := Topology.classifyingNatTrans (alphaBaseChangeIso j R adj hR h C).hom
    rw [classifyingMap_comp] at H
    exact homotopyInverse_cancel_before _ _ (hF C) (homotopyInverse_of_homotopic H (hF 0))
  have hβ (C : E) : HasHomotopyInverse (classifyingMap (fiberBaseChange p R (beta h C))) := by
    have H : (classifyingMap (F C ⋙ fiberBaseChange p R (beta h C))).Homotopic
        (classifyingMap (secondTranslation C ⋙ F 0)) :=
      Topology.classifyingNatTrans (betaBaseChangeIso j R adj hR h C).hom
    rw [classifyingMap_comp (F C) (fiberBaseChange p R (beta h C)),
      classifyingMap_comp (secondTranslation C) (F 0)] at H
    exact homotopyInverse_cancel_before _ _ (hF C) (homotopyInverse_of_homotopic H
      (homotopyInverse_comp _ _ (SecondStabilization.secondTranslation_hasHomotopyInverse C) (hF 0)))
  exact fun {_ _} f => allBaseChange_of_zero h p R hc hα hβ f

end StrictFiberComparison

section SplitComparison

open CategoryTheory.Functor Specs.ExtensionBase
open SecondStabilization.TwiceStabilized
open StabilizedFiberCombining
  (insertZero insertZero_combine unitFiber_combine splitExtensions_realized_leftInverse)
open Specs.StabilizedFiberCombining (swapSlots)
open P202Specs.Topology (HasHomotopyInverse)
open P202.Topology (homotopyInverse_comp)
open private classifyingMap classifyingMap_comp classifyingMap_id
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization

variable {E : Type u} [SmallCategory E] [Preadditive E] [HasFiniteBiproducts E]
variable {A : ExactStructureData E} {C : E}

/-- The strict fiber at the extension with identity quotient realizes to the
whole second stabilization. -/
private theorem unitFiberInclusion_hasHomotopyInverse (h : IsSplit A) :
    HasHomotopyInverse (classifyingMap
      (Fiber.fiberInclusion : (toExtensions (A := A) (C := C)).Fiber (unit h C) ⥤
        SecondStabilization.TwiceStabilized A C)) := by
  let p := toExtensions (A := A) (C := C)
  apply CocartesianFiberComparison.cocartesianFiberInclusion_over_contraction p (unit h C)
  · exact exists_cocartesian_spec
  · exact StabilizedExtensionBase.contractible A h C
  · intro I J g
    obtain ⟨r, rfl⟩ := Quotient.exists_rep g
    exact ⟨Fractions E, inferInstance, fiberModel I, paddedFiber J r.summand,
      extensionTransport r, extensionTransport_cocartesian_spec r,
      fiberModel_hasHomotopyInverse I, paddedFiber_hasHomotopyInverse J r.summand⟩

/-- Combining the fiber at the unit identifies it with the split extensions
after the slot swap. Inserting zero gives a right inverse to combining, and
the kernel coordinates give a left inverse to the split-extension map. -/
private theorem splitExtensions_hasHomotopyInverse (h : IsSplit A) (C : E) :
    HasHomotopyInverse (classifyingMap (splitExtensions h C)) := by
  let F := splitExtensions h C
  let M := fiberModel (unit h C) ⋙ Fiber.fiberInclusion
  let G := combineExtensions (A := A) (C := C)
  let J := insertZero (A := A) (C := C)
  let S : Fractions E ⥤ Fractions E := swapSlots
  have hM : HasHomotopyInverse (classifyingMap M) := by
    rw [show M = fiberModel (unit h C) ⋙ Fiber.fiberInclusion from rfl, classifyingMap_comp]
    exact homotopyInverse_comp _ _ (fiberModel_hasHomotopyInverse (unit h C))
      (unitFiberInclusion_hasHomotopyInverse h)
  obtain ⟨r, _, hr⟩ := hM
  have hcompare : (classifyingMap (M ⋙ G)).Homotopic (classifyingMap (S ⋙ F)) :=
    Topology.classifyingNatTrans (unitFiber_combine h C).hom
  rw [classifyingMap_comp M G, classifyingMap_comp S F] at hcompare
  have hcomp : ((classifyingMap F).comp ((classifyingMap S).comp r)).Homotopic
      (classifyingMap G) := by
    rw [← ContinuousMap.comp_assoc]
    refine (hcompare.symm.comp (ContinuousMap.Homotopic.refl r)).trans ?_
    simpa only [ContinuousMap.comp_assoc, ContinuousMap.comp_id] using
      (ContinuousMap.Homotopic.refl (classifyingMap G)).comp hr
  have hsect : ((classifyingMap G).comp (classifyingMap J)).Homotopic (ContinuousMap.id _) := by
    rw [← classifyingMap_comp, ← classifyingMap_id]
    exact Topology.classifyingNatTrans insertZero_combine.hom
  let rightInverse := ((classifyingMap S).comp r).comp (classifyingMap J)
  have hright : ((classifyingMap F).comp rightInverse).Homotopic (ContinuousMap.id _) := by
    simpa only [rightInverse, ContinuousMap.comp_assoc] using
      (hcomp.comp (ContinuousMap.Homotopic.refl (classifyingMap J))).trans hsect
  let leftInverse := classifyingMap (SecondStabilization.kernelCoordinates A C ⋙ S)
  have hleft : (leftInverse.comp (classifyingMap F)).Homotopic (ContinuousMap.id _) :=
    splitExtensions_realized_leftInverse h C
  have hleft_right : leftInverse.Homotopic rightInverse := by
    have hl : (leftInverse.comp ((classifyingMap F).comp rightInverse)).Homotopic leftInverse := by
      simpa only [ContinuousMap.comp_id] using
        (ContinuousMap.Homotopic.refl leftInverse).comp hright
    have hr' : ((leftInverse.comp (classifyingMap F)).comp rightInverse).Homotopic rightInverse := by
      simpa only [ContinuousMap.id_comp] using
        hleft.comp (ContinuousMap.Homotopic.refl rightInverse)
    exact hl.symm.trans (by simpa only [ContinuousMap.comp_assoc] using hr')
  exact ⟨leftInverse, hleft,
    ((ContinuousMap.Homotopic.refl (classifyingMap F)).comp hleft_right).trans hright⟩

theorem splitComparison : SplitComparison.{u} := by
  intro E _ _ _ A h C
  exact ⟨splitExtensions h C, StabilizedFiberCombining.splitExtensions_spec h C,
    splitExtensions_hasHomotopyInverse h C⟩

end SplitComparison

theorem baseChangeEquivalences : BaseChangeEquivalences.{u} :=
  baseChangeEquivalences_of_splitComparison splitComparison

end KTheoryFoundations.StabilizedFiberEquivalence
