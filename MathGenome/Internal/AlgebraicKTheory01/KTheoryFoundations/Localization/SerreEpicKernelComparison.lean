import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Localization.SerreEpicKernelComparison
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Localization.SerreQuotient
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.QuillenCategory
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.QuillenA
import Mathlib.CategoryTheory.Abelian.CommSq
import Batteries.Tactic.OpenPrivate

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace KTheoryFoundations.SerreEpicKernelComparison

open Specs.D04EpiKernel (IsStandard Compatible Hom epic KernelTarget Restricts IsKernelAction)
open QuillenCategory (ofSpan ofSpan_eq_iff spanOfPullback comp_of_pullback)

attribute [local instance] Abelian.hasFiniteBiproducts
open private eq_epiSpan epiSpan_comp epiSpan_injective
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.QuillenCategory

open Specs.D04EpiKernel (KernelComma rightSaturated identityEpicOver
  HasKernelReflection HasSaturatedInitial)

abbrev Over := @Specs.D04EpiKernel.Over
abbrev overCategory := @Specs.D04EpiKernel.overCategory
abbrev EpicOver := @Specs.D04EpiKernel.EpicOver
abbrev kernelObject := @Specs.D04EpiKernel.kernelObject

variable {A : Type u} [Category.{v} A] [Abelian A]
variable {P : ObjectProperty A} [P.IsSerreClass] {N : A} {E : ExactStructure A}
variable {B : ExactStructure P.FullSubcategory}

def ofCompatibleSpan {X Y : Over P N E} (S : QuillenCategory.Span E X.obj Y.obj)
    (w : Compatible S) : X ⟶ Y :=
  ⟨ofSpan (X := ⟨X.obj⟩) (Y := ⟨Y.obj⟩) S, ⟨S, rfl, w⟩⟩

theorem exists_compatibleSpan {X Y : Over P N E} (f : X ⟶ Y) :
    ∃ (S : QuillenCategory.Span E X.obj Y.obj) (w : Compatible S),
      ofCompatibleSpan S w = f := by
  obtain ⟨S, hS, w⟩ := f.property
  exact ⟨S, w, Subtype.ext hS⟩

private theorem standardEpi {C : Type*} [Category* C] [Abelian C]
    {D : ExactStructure C} (hD : IsStandard D)
    {X Y : C} (p : X ⟶ Y) [Epi p] : D.AdmissibleEpi p :=
  ⟨kernel p, kernel.ι p, kernel.condition p,
    (hD _).2 (ShortComplex.ShortExact.mk' (ShortComplex.kernelSequence_exact p)
      inferInstance inferInstance)⟩

private theorem standardMono {C : Type*} [Category* C] [Abelian C]
    {D : ExactStructure C} (hD : IsStandard D)
    {X Y : C} (i : X ⟶ Y) [Mono i] : D.AdmissibleMono i :=
  ⟨cokernel i, cokernel.π i, cokernel.condition i,
    (hD _).2 (ShortComplex.ShortExact.mk' (ShortComplex.cokernelSequence_exact i)
      inferInstance inferInstance)⟩

private def kernelAlong {X Y : A} {a : X ⟶ N} {b : Y ⟶ N}
    (f : X ⟶ Y) (w : f ≫ b = a) : kernel a ⟶ kernel b :=
  kernel.lift b (kernel.ι a ≫ f) (by simp [w])

@[reassoc (attr := simp)]
private theorem kernelAlong_ι {X Y : A} {a : X ⟶ N} {b : Y ⟶ N}
    (f : X ⟶ Y) (w : f ≫ b = a) :
    kernelAlong f w ≫ kernel.ι b = kernel.ι a ≫ f := by simp [kernelAlong]

private theorem kernelAlong_comp {X Y Z : A} {a : X ⟶ N} {b : Y ⟶ N} {c : Z ⟶ N}
    (f : X ⟶ Y) (g : Y ⟶ Z) (wf : f ≫ b = a) (wg : g ≫ c = b) :
    kernelAlong f wf ≫ kernelAlong g wg =
      kernelAlong (f ≫ g) (by simp [wf, wg]) := by
  apply (cancel_mono (kernel.ι c)).1
  simp

private def kernelAlongIso {X Y : A} {a : X ⟶ N} {b : Y ⟶ N}
    (e : X ≅ Y) (w : e.hom ≫ b = a) : kernel a ≅ kernel b where
  hom := kernelAlong e.hom w
  inv := kernelAlong e.inv (by rw [← w, Iso.inv_hom_id_assoc])
  hom_inv_id := by apply (cancel_mono (kernel.ι a)).1; simp
  inv_hom_id := by apply (cancel_mono (kernel.ι b)).1; simp

/-- The kernel of the composite is the inverse image of the kernel. -/
private theorem kernelAlong_pullback {X Y : A} {a : X ⟶ N} {b : Y ⟶ N}
    (f : X ⟶ Y) (w : f ≫ b = a) :
    IsPullback (kernel.ι a) (kernelAlong f w) f (kernel.ι b) := by
  refine IsPullback.mk' (kernelAlong_ι f w).symm (fun _ _ _ h _ => (cancel_mono _).1 h) ?_
  intro T x y h
  have hz : x ≫ a = 0 := by rw [← w, ← Category.assoc, h, Category.assoc, kernel.condition,
    comp_zero]
  refine ⟨kernel.lift a x hz, by simp, ?_⟩
  apply (cancel_mono (kernel.ι b)).1
  simpa using h

private theorem kernelAlong_epi {X Y : A} {a : X ⟶ N} {b : Y ⟶ N}
    (f : X ⟶ Y) (w : f ≫ b = a) [Epi f] : Epi (kernelAlong f w) :=
  Abelian.epi_snd_of_isLimit f (kernel.ι b) (kernelAlong_pullback f w).isLimit

private theorem kernelAlong_mono {X Y : A} {a : X ⟶ N} {b : Y ⟶ N}
    (f : X ⟶ Y) (w : f ≫ b = a) [Mono f] : Mono (kernelAlong f w) :=
  (kernelAlong_pullback f w).mono_snd_of_mono

def restrictSpan (hB : IsStandard B) {X Y : Over P N E}
    (S : QuillenCategory.Span E X.obj Y.obj) (w : Compatible S) :
    QuillenCategory.Span B (kernelObject X) (kernelObject Y) := by
  let l := kernelAlong (b := X.hom) S.l rfl
  let r := kernelAlong S.r w.symm
  have : Epi S.l := E.epi_of_admissibleEpi S.wl
  have : Mono S.r := E.mono_of_admissibleMono S.wr
  have : Epi l := kernelAlong_epi _ _
  have : Mono r := kernelAlong_mono _ _
  let K : P.FullSubcategory := ⟨kernel (S.l ≫ X.hom), P.prop_of_mono r (kernelObject Y).property⟩
  let lB : K ⟶ kernelObject X := P.homMk l
  let rB : K ⟶ kernelObject Y := P.homMk r
  have : Epi lB := P.ι.epi_of_epi_map (f := lB) ‹Epi l›
  have : Mono rB := P.ι.mono_of_mono_map (f := rB) ‹Mono r›
  exact ⟨K, lB, rB, standardEpi hB lB, standardMono hB rB⟩

theorem restrictSpan_restricts (hB : IsStandard B) {X Y : Over P N E}
    (S : QuillenCategory.Span E X.obj Y.obj) (w : Compatible S) :
    Restricts S (restrictSpan hB S w) := by
  refine ⟨Iso.refl (kernel (S.l ≫ X.hom)), ?_, ?_⟩
  · change kernelAlong S.l rfl ≫ kernel.ι X.hom = _
    exact (kernelAlong_ι _ _).trans (Category.id_comp _).symm
  · change kernelAlong S.r w.symm ≫ kernel.ι Y.hom = _
    exact (kernelAlong_ι _ _).trans (Category.id_comp _).symm

private theorem restrictSpan_eq {X Y : Over P N E} (hB : IsStandard B)
    (S : QuillenCategory.Span E X.obj Y.obj) (w : Compatible S)
    (T : QuillenCategory.Span B (kernelObject X) (kernelObject Y))
    (hT : Restricts S T) :
    ofSpan (X := ⟨kernelObject X⟩) (Y := ⟨kernelObject Y⟩) T =
      ofSpan (restrictSpan hB S w) := by
  obtain ⟨e, hl, hr⟩ := hT
  apply ofSpan_eq_iff.mpr
  refine ⟨P.fullyFaithfulι.preimageIso e, ?_, ?_⟩
  · apply P.ι.map_injective
    change e.hom ≫ kernelAlong S.l rfl = T.l.hom
    apply (cancel_mono (kernel.ι X.hom)).1
    rw [Category.assoc, kernelAlong_ι]
    exact hl.symm
  · apply P.ι.map_injective
    change e.hom ≫ kernelAlong S.r w.symm = T.r.hom
    apply (cancel_mono (kernel.ι Y.hom)).1
    rw [Category.assoc, kernelAlong_ι]
    exact hr.symm

private theorem restrictSpan_congr {X Y : Over P N E} (hB : IsStandard B)
    (S T : QuillenCategory.Span E X.obj Y.obj) (wS : Compatible S) (wT : Compatible T)
    (h : ofCompatibleSpan S wS = ofCompatibleSpan T wT) :
    ofSpan (X := ⟨kernelObject X⟩) (Y := ⟨kernelObject Y⟩) (restrictSpan hB S wS) =
      ofSpan (restrictSpan hB T wT) := by
  have h' : ofSpan (X := ⟨X.obj⟩) (Y := ⟨Y.obj⟩) S = ofSpan T :=
    congrArg Subtype.val h
  obtain ⟨e, hl, hr⟩ := ofSpan_eq_iff.mp h'
  apply restrictSpan_eq hB T wT
  refine ⟨kernelAlongIso e (by rw [← Category.assoc, hl]), ?_, ?_⟩
  · change kernelAlong S.l rfl ≫ kernel.ι X.hom = _
    simp only [kernelAlong_ι, kernelAlongIso, kernelAlong_ι_assoc, hl]
  · change kernelAlong S.r wS.symm ≫ kernel.ι Y.hom = _
    simp only [kernelAlong_ι, kernelAlongIso, kernelAlong_ι_assoc, hr]

/-- Taking kernels of a diagram over a common target preserves its pullbacks. -/
private theorem kernelAlong_isPullback {X Y Z W : A}
    {f : W ⟶ X} {g : W ⟶ Y} {i : X ⟶ Z} {j : Y ⟶ Z}
    (sq : IsPullback f g i j)
    {a : W ⟶ N} {b : X ⟶ N} {c : Y ⟶ N} {d : Z ⟶ N}
    (hf : f ≫ b = a) (hg : g ≫ c = a) (hi : i ≫ d = b) (hj : j ≫ d = c) :
    IsPullback (kernelAlong f hf) (kernelAlong g hg)
      (kernelAlong i hi) (kernelAlong j hj) := by
  refine IsPullback.mk' ?_ ?_ ?_
  · apply (cancel_mono (kernel.ι d)).1
    simp [sq.w]
  · intro T x y hx hy
    apply (cancel_mono (kernel.ι a)).1
    apply sq.hom_ext
    · simpa using hx =≫ kernel.ι b
    · simpa using hy =≫ kernel.ι c
  · intro T x y h
    have h' : (x ≫ kernel.ι b) ≫ i = (y ≫ kernel.ι c) ≫ j := by
      simpa using h =≫ kernel.ι d
    let l := sq.lift (x ≫ kernel.ι b) (y ≫ kernel.ι c) h'
    have hl : l ≫ a = 0 := by
      rw [← hf, ← Category.assoc]
      simp [l]
    refine ⟨kernel.lift a l hl, ?_, ?_⟩
    · apply (cancel_mono (kernel.ι b)).1
      simp [l]
    · apply (cancel_mono (kernel.ι c)).1
      simp [l]

theorem compatibleSpan_comp {X Y Z : Over P N E}
    (S : QuillenCategory.Span E X.obj Y.obj) (T : QuillenCategory.Span E Y.obj Z.obj)
    (hS : Compatible S) (hT : Compatible T)
    {W : A} {f : W ⟶ S.apex} {g : W ⟶ T.apex} (sq : IsPullback f g S.r T.l) :
    Compatible (spanOfPullback S T sq) := by
  change (f ≫ S.l) ≫ X.hom = (g ≫ T.r) ≫ Z.hom
  rw [Category.assoc, Category.assoc, hS, ← hT, ← Category.assoc, ← Category.assoc, sq.w]

theorem ofCompatibleSpan_comp {X Y Z : Over P N E}
    (S : QuillenCategory.Span E X.obj Y.obj) (T : QuillenCategory.Span E Y.obj Z.obj)
    (hS : Compatible S) (hT : Compatible T)
    {W : A} {f : W ⟶ S.apex} {g : W ⟶ T.apex} (sq : IsPullback f g S.r T.l) :
    ofCompatibleSpan S hS ≫ ofCompatibleSpan T hT =
      ofCompatibleSpan (spanOfPullback S T sq) (compatibleSpan_comp S T hS hT sq) :=
  Subtype.ext (comp_of_pullback (X := ⟨X.obj⟩) (Y := ⟨Y.obj⟩) (Z := ⟨Z.obj⟩) S T sq)

omit [Abelian A] [P.IsSerreClass] in
private theorem fullSubcategory_pullback {W X Y Z : P.FullSubcategory}
    {f : W ⟶ X} {g : W ⟶ Y} {i : X ⟶ Z} {j : Y ⟶ Z}
    (sq : IsPullback f.hom g.hom i.hom j.hom) : IsPullback f g i j := by
  refine IsPullback.mk' (P.ι.map_injective sq.w) ?_ ?_
  · intro L x y hx hy
    exact P.ι.map_injective (sq.hom_ext
      (congrArg (fun a => a.hom) hx) (congrArg (fun a => a.hom) hy))
  · intro L x y h
    let l := sq.lift x.hom y.hom (congrArg (fun a => a.hom) h)
    exact ⟨P.homMk l, P.ι.map_injective (sq.lift_fst ..),
      P.ι.map_injective (sq.lift_snd ..)⟩

private theorem restrictSpan_comp {X Y Z : Over P N E} (hB : IsStandard B)
    (S : QuillenCategory.Span E X.obj Y.obj) (T : QuillenCategory.Span E Y.obj Z.obj)
    (hS : Compatible S) (hT : Compatible T)
    {W : A} {f : W ⟶ S.apex} {g : W ⟶ T.apex} (sq : IsPullback f g S.r T.l) :
    ofSpan (X := ⟨kernelObject X⟩) (Y := ⟨kernelObject Y⟩) (restrictSpan hB S hS) ≫
      ofSpan (Y := ⟨kernelObject Z⟩) (restrictSpan hB T hT) =
      ofSpan (restrictSpan hB (spanOfPullback S T sq) (compatibleSpan_comp S T hS hT sq)) := by
  let U := restrictSpan hB (spanOfPullback S T sq) (compatibleSpan_comp S T hS hT sq)
  let S' := restrictSpan hB S hS
  let T' := restrictSpan hB T hT
  have hf : f ≫ (S.l ≫ X.hom) = (f ≫ S.l) ≫ X.hom := (Category.assoc ..).symm
  have hg : g ≫ (T.l ≫ Y.hom) = (f ≫ S.l) ≫ X.hom := by
    calc
      g ≫ T.l ≫ Y.hom = (g ≫ T.l) ≫ Y.hom := (Category.assoc ..).symm
      _ = (f ≫ S.r) ≫ Y.hom := by rw [sq.w]
      _ = (f ≫ S.l) ≫ X.hom := by rw [Category.assoc, Category.assoc, hS]
  let f' : U.apex ⟶ S'.apex := P.homMk (kernelAlong f hf)
  let g' : U.apex ⟶ T'.apex := P.homMk (kernelAlong g hg)
  have sq' : IsPullback f'.hom g'.hom S'.r.hom T'.l.hom :=
    kernelAlong_isPullback sq hf hg hS.symm rfl
  have sqB : IsPullback f' g' S'.r T'.l := fullSubcategory_pullback sq'
  change ofSpan (X := ⟨kernelObject X⟩) (Y := ⟨kernelObject Y⟩) S' ≫
    ofSpan (Y := ⟨kernelObject Z⟩) T' = ofSpan U
  refine (comp_of_pullback (X := ⟨kernelObject X⟩) (Y := ⟨kernelObject Y⟩)
    (Z := ⟨kernelObject Z⟩) S' T' sqB).trans ?_
  apply ofSpan_eq_iff.mpr
  refine ⟨Iso.refl _, ?_, ?_⟩
  · apply P.ι.map_injective
    change 𝟙 _ ≫ kernelAlong (f ≫ S.l) rfl = kernelAlong f hf ≫ kernelAlong S.l rfl
    rw [Category.id_comp, kernelAlong_comp]
  · apply P.ι.map_injective
    change 𝟙 _ ≫ kernelAlong (g ≫ T.r) (compatibleSpan_comp S T hS hT sq).symm = kernelAlong g hg ≫ kernelAlong T.r hT.symm
    rw [Category.id_comp, kernelAlong_comp]

private def kernelMap {X Y : Over P N E} (hB : IsStandard B) (f : X ⟶ Y) :
    (⟨kernelObject X⟩ : KernelTarget P B) ⟶ ⟨kernelObject Y⟩ :=
  let rf := exists_compatibleSpan f
  ofSpan (restrictSpan hB rf.choose rf.choose_spec.choose)

theorem kernelMap_ofCompatibleSpan {X Y : Over P N E} (hB : IsStandard B)
    (S : QuillenCategory.Span E X.obj Y.obj) (hS : Compatible S) :
    kernelMap hB (ofCompatibleSpan S hS) = ofSpan (restrictSpan hB S hS) :=
  restrictSpan_congr hB _ _ _ _ (exists_compatibleSpan (ofCompatibleSpan S hS)).choose_spec.choose_spec

/-- The kernel functor, on the entire category of arrows inverted by the quotient. -/
def kernelFunctor (P : ObjectProperty A) [P.IsSerreClass] (N : A)
    (E : ExactStructure A) {B : ExactStructure P.FullSubcategory} (hB : IsStandard B) :
    Over P N E ⥤ KernelTarget P B where
  obj X := ⟨kernelObject X⟩
  map := kernelMap hB
  map_id X := by
    let S : QuillenCategory.Span E X.obj X.obj := Span.id X.obj
    have w : Compatible S := rfl
    change kernelMap hB (ofCompatibleSpan S w) = 𝟙 _
    rw [kernelMap_ofCompatibleSpan, QuillenCategory.id_eq_ofSpan]
    apply ofSpan_eq_iff.mpr
    let e := kernelAlongIso (a := 𝟙 X.obj ≫ X.hom) (b := X.hom) (Iso.refl X.obj) rfl
    refine ⟨P.fullyFaithfulι.preimageIso e, ?_, ?_⟩
    · apply P.ι.map_injective
      change e.hom ≫ 𝟙 _ = kernelAlong (b := X.hom) (𝟙 X.obj) rfl
      rw [Category.comp_id]
      rfl
    · apply P.ι.map_injective
      change e.hom ≫ 𝟙 _ = kernelAlong (b := X.hom) (𝟙 X.obj) rfl
      rw [Category.comp_id]
      rfl
  map_comp {X Y Z} f g := by
    obtain ⟨S, hS, rfl⟩ := exists_compatibleSpan f
    obtain ⟨T, hT, rfl⟩ := exists_compatibleSpan g
    let sq := IsPullback.of_hasPullback S.r T.l
    rw [ofCompatibleSpan_comp S T hS hT sq]
    simp only [kernelMap_ofCompatibleSpan]
    exact (restrictSpan_comp hB S T hS hT sq).symm

theorem kernelFunctor_action (P : ObjectProperty A) [P.IsSerreClass] (N : A)
    (E : ExactStructure A) {B : ExactStructure P.FullSubcategory} (hB : IsStandard B) :
    IsKernelAction P N E (kernelFunctor P N E hB) := by
  refine ⟨(fun X => by rfl), fun X Y S hS => ⟨restrictSpan hB S hS, restrictSpan_restricts hB S hS, ?_⟩⟩
  change kernelMap hB (ofCompatibleSpan S hS) = 𝟙 _ ≫ ofSpan (restrictSpan hB S hS) ≫ 𝟙 _
  simpa only [Category.id_comp, Category.comp_id] using kernelMap_ofCompatibleSpan hB S hS

theorem kernelConstruction : Specs.D04EpiKernel.KernelConstruction.{u,v} := by
  intro A _ _ P _ N E B hB
  exact ⟨kernelFunctor P N E hB, kernelFunctor_action P N E hB⟩


private theorem kernelFunctor_unique {hB : IsStandard B}
    {F : Over P N E ⥤ KernelTarget P B} (hF : IsKernelAction P N E F) :
    F = kernelFunctor P N E hB := by
  obtain ⟨ho, hm⟩ := hF
  refine CategoryTheory.Functor.ext ho (fun X Y f => ?_)
  obtain ⟨S, w, rfl⟩ := exists_compatibleSpan f
  obtain ⟨T, hr, he⟩ := hm X Y S w
  have ht := restrictSpan_eq hB S w T hr
  change F.map (ofCompatibleSpan S w) =
    eqToHom (ho X) ≫ kernelMap hB (ofCompatibleSpan S w) ≫ eqToHom (ho Y).symm
  rw [kernelMap_ofCompatibleSpan, ← ht]
  exact he

private theorem isPushout_of_pullback_of_epi {U X Y Z : A}
    {f : U ⟶ X} {g : U ⟶ Y} {r : X ⟶ Z} {b : Y ⟶ Z}
    (sq : IsPullback f g r b) [Epi (biprod.desc r (-b))] :
    IsPushout f g r b := by
  let hk := Abelian.epiIsCokernelOfKernel sq.kernelFork sq.isLimitKernelFork
  refine IsPushout.mk' sq.w ?_ ?_
  · intro W x y hx hy
    apply Cofork.IsColimit.hom_ext hk
    change biprod.desc r (-b) ≫ x = biprod.desc r (-b) ≫ y
    apply biprod.hom_ext'
    · simpa using hx
    · simpa using congrArg Neg.neg hy
  · intro W x y h
    let c := CokernelCofork.ofπ (biprod.desc x (-y)) (by simp [h] :
      biprod.lift f g ≫ biprod.desc x (-y) = 0)
    let d : Z ⟶ W := hk.desc c
    have hd : biprod.desc r (-b) ≫ d = biprod.desc x (-y) := hk.fac c WalkingParallelPair.one
    refine ⟨d, ?_, ?_⟩
    · simpa using (biprod.inl ≫= hd)
    · simpa using (biprod.inr ≫= hd)

private theorem isPullback_of_pushout_of_mono {U X Y Z : A}
    {f : U ⟶ X} {g : U ⟶ Y} {r : X ⟶ Z} {b : Y ⟶ Z}
    (sq : IsPushout f g r b) [Mono f] :
    IsPullback f g r b := by
  have : Mono (biprod.lift f (-g)) :=
    mono_of_mono_fac (biprod.lift_fst f (-g))
  let hk := Abelian.monoIsKernelOfCokernel sq.cokernelCofork sq.isColimitCokernelCofork
  refine IsPullback.mk' sq.w (fun _ _ _ hx _ => (cancel_mono f).1 hx) ?_
  intro W x y h
  let c := KernelFork.ofι (biprod.lift x (-y)) (by simp [h] :
    biprod.lift x (-y) ≫ biprod.desc r b = 0)
  let d : W ⟶ U := hk.lift c
  have hd : d ≫ biprod.lift f (-g) = biprod.lift x (-y) := hk.fac c WalkingParallelPair.zero
  exact ⟨d, by simpa using (hd =≫ biprod.fst), by simpa using (hd =≫ biprod.snd)⟩

private theorem hom_ext_of_epi_over {X Y K W : A}
    {h : Y ⟶ N} {i : X ⟶ Y} [Epi h] [Epi (i ≫ h)]
    {q : K ⟶ kernel h} [Epi q] {f g : Y ⟶ W}
    (hi : i ≫ f = i ≫ g) (hq : (q ≫ kernel.ι h) ≫ f = (q ≫ kernel.ι h) ≫ g) :
    f = g := by
  have hz : kernel.ι h ≫ (f - g) = 0 := by
    apply (cancel_epi q).1
    simp only [Category.assoc, comp_zero] at hq ⊢
    rw [Preadditive.comp_sub, Preadditive.comp_sub, hq, sub_self]
  let s := CokernelCofork.ofπ (f - g) hz
  let hs := Abelian.epiIsCokernelOfKernel (KernelFork.ofι (kernel.ι h) (kernel.condition h))
    (kernelIsKernel h)
  let d := hs.desc s
  have hd : h ≫ d = f - g := hs.fac s WalkingParallelPair.one
  have hd0 : d = 0 := by
    apply (cancel_epi (i ≫ h)).1
    rw [Category.assoc, hd, Preadditive.comp_sub, hi, sub_self, comp_zero]
  rw [hd0, comp_zero] at hd
  exact sub_eq_zero.mp hd.symm

private theorem epi_of_epi_on_kernel {X Y : A}
    {a : X ⟶ N} {b : Y ⟶ N} (i : X ⟶ Y) (w : i ≫ b = a)
    [Epi a] [Epi b] [Epi (kernelAlong i w)] : Epi i := by
  have : Epi (i ≫ b) := w.symm ▸ (inferInstance : Epi a)
  constructor
  intro C f g h
  apply hom_ext_of_epi_over (i := i) (q := kernelAlong i w) h
  rw [kernelAlong_ι, Category.assoc, Category.assoc, h]

private def graphSpan {X Y : A} (E : ExactStructure A) (i : X ⟶ Y)
    (hi : E.AdmissibleMono i) : QuillenCategory.Span E X Y :=
  ⟨X, 𝟙 X, i, E.admissibleEpi_id _, hi⟩

private theorem restrict_graph (hB : IsStandard B)
    {X Y : Over P N E} {i : X.obj ⟶ Y.obj} (hi : E.AdmissibleMono i)
    (w : i ≫ Y.hom = X.hom) :
    (kernelFunctor P N E hB).map
      (ofCompatibleSpan (graphSpan E i hi) (by change 𝟙 X.obj ≫ X.hom = i ≫ Y.hom; rw [Category.id_comp, w])) =
    ofSpan (graphSpan B (P.homMk (kernelAlong i w)) (hi := by
      have : Mono i := E.mono_of_admissibleMono hi
      have := kernelAlong_mono i w
      have : Mono (P.homMk (X := kernelObject X) (Y := kernelObject Y) (kernelAlong i w)) :=
        P.ι.mono_of_mono_map (show Mono (kernelAlong i w) by infer_instance)
      exact standardMono hB _)) := by
  classical
  rw [show (kernelFunctor P N E hB).map _ = kernelMap hB _ from rfl,
    kernelMap_ofCompatibleSpan]
  symm
  apply restrictSpan_eq
  let e := kernelAlongIso (a := X.hom) (b := 𝟙 X.obj ≫ X.hom) (Iso.refl X.obj) (by simp)
  refine ⟨e, ?_, ?_⟩
  · change 𝟙 _ ≫ kernel.ι X.hom = e.hom ≫ kernel.ι (𝟙 X.obj ≫ X.hom) ≫ 𝟙 X.obj
    simp [e, kernelAlongIso]
  · change kernelAlong i w ≫ kernel.ι Y.hom = e.hom ≫ kernel.ι (𝟙 X.obj ≫ X.hom) ≫ i
    simp [e, kernelAlongIso]


private theorem comp_epiSpan_iff {C : Type*} [Category* C] [Abelian C]
    {D : ExactStructure C} {X Y Z : QuillenCategory D}
    (R : QuillenCategory.Span D X.obj Y.obj) (S : QuillenCategory.Span D X.obj Z.obj)
    {q : Z.obj ⟶ Y.obj} (hq : D.AdmissibleEpi q) :
    ofSpan (X := X) (Y := Y) R ≫ ofSpan (Y := Z) (QuillenCategory.epiSpan hq) = ofSpan S ↔
      ∃ d : S.apex ⟶ R.apex, IsPullback d S.r R.r q ∧ d ≫ R.l = S.l := by
  constructor
  · intro h
    let sq := IsPullback.of_hasPullback R.r q
    rw [comp_of_pullback R (QuillenCategory.epiSpan hq) sq] at h
    obtain ⟨e, el, er⟩ := ofSpan_eq_iff.mp h.symm
    have er' : e.hom ≫ pullback.snd R.r q = S.r := by
      simpa [spanOfPullback, QuillenCategory.epiSpan] using er
    refine ⟨e.hom ≫ pullback.fst _ _, ?_, by simpa [spanOfPullback, Category.assoc] using el⟩
    exact sq.of_iso' e (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp) (by simpa using er') (by simp) (by simp)
  · rintro ⟨d, sq, hl⟩
    rw [comp_of_pullback R (QuillenCategory.epiSpan hq) sq]
    exact ofSpan_eq_iff.mpr ⟨Iso.refl _, by simpa [spanOfPullback] using hl.symm,
      by simp [spanOfPullback, QuillenCategory.epiSpan]⟩

private theorem normalization {C : Type*} [Category* C] [Abelian C]
    {D : ExactStructure C} (hD : IsStandard D) {X Y : QuillenCategory D}
    (S : QuillenCategory.Span D X.obj Y.obj) [IsIso S.r] :
    ∃ (q : Y.obj ⟶ X.obj) (hq : D.AdmissibleEpi q),
      q = inv S.r ≫ S.l ∧ ofSpan (X := X) (Y := Y) S = ofSpan (QuillenCategory.epiSpan hq) := by
  have : Epi S.l := D.epi_of_admissibleEpi S.wl
  let hq := standardEpi hD (inv S.r ≫ S.l)
  exact ⟨_, hq, rfl, eq_epiSpan S hq⟩

private theorem markingPullback (hB : IsStandard B) {X Y : Over P N E}
    (D : QuillenCategory.Span E X.obj Y.obj) (hD : Compatible D)
    {T : QuillenCategory B} (S : QuillenCategory.Span B (kernelObject X) T.obj)
    {q : T.obj ⟶ kernelObject Y} (hq : B.AdmissibleEpi q)
    (h : ofSpan (X := ⟨kernelObject X⟩) (Y := ⟨kernelObject Y⟩) (restrictSpan hB D hD) ≫
          ofSpan (Y := T) (QuillenCategory.epiSpan hq) = ofSpan S) :
    ∃ d : S.apex.obj ⟶ D.apex,
      IsPullback d S.r.hom D.r (q.hom ≫ kernel.ι Y.hom) ∧
      d ≫ D.l = S.l.hom ≫ kernel.ι X.hom := by
  obtain ⟨d, sq, hl⟩ := (comp_epiSpan_iff _ _ hq).1 h
  have : PreservesFiniteLimits P.ι := (SerreQuotient.inclusion_exact P).1
  have sq' := P.ι.map_isPullback sq
  refine ⟨d.hom ≫ kernel.ι (D.l ≫ X.hom), ?_, ?_⟩
  · exact sq'.paste_horiz (kernelAlong_pullback D.r hD.symm)
  · have hl' := congrArg (fun a => a.hom) hl
    change d.hom ≫ kernelAlong D.l rfl = S.l.hom at hl'
    simpa only [Category.assoc, kernelAlong_ι] using (hl' =≫ kernel.ι X.hom)

private theorem rightIso_of_saturated_comp (hB : IsStandard B) {X Y : Over P N E}
    [Epi X.hom] [Epi Y.hom]
    (D : QuillenCategory.Span E X.obj Y.obj) (hD : Compatible D)
    {T : QuillenCategory B}
    {p : T.obj ⟶ kernelObject X} (hp : B.AdmissibleEpi p)
    {q : T.obj ⟶ kernelObject Y} (hq : B.AdmissibleEpi q)
    (h : ofSpan (X := ⟨kernelObject X⟩) (Y := ⟨kernelObject Y⟩) (restrictSpan hB D hD) ≫
        ofSpan (Y := T) (QuillenCategory.epiSpan hq) =
        ofSpan (QuillenCategory.epiSpan hp)) :
    IsIso D.r := by
  obtain ⟨d, sq, _⟩ := (comp_epiSpan_iff _ _ hq).1 h
  have : Epi q := B.epi_of_admissibleEpi hq
  have : P.ι.PreservesEpimorphisms :=
    P.preservesEpimorphisms_ι_of_isNormalMonoCategory
  have : Epi q.hom := inferInstanceAs (Epi (P.ι.map q))
  have hd : d.hom ≫ kernelAlong D.r hD.symm = q.hom := by
    have w := congrArg (fun a => a.hom) sq.w
    change d.hom ≫ kernelAlong D.r hD.symm = (𝟙 T.obj.obj) ≫ q.hom at w
    rw [Category.id_comp] at w
    exact w
  have : Epi (kernelAlong D.r hD.symm) := epi_of_epi_fac hd
  have : Epi D.l := E.epi_of_admissibleEpi D.wl
  have : Mono D.r := E.mono_of_admissibleMono D.wr
  have : Epi D.r := epi_of_epi_on_kernel D.r hD.symm
  exact isIso_of_mono_of_epi D.r

private theorem jointlyEpi_over {X Y K : A}
    {h : Y ⟶ N} {i : X ⟶ Y} [Epi h] [Epi (i ≫ h)]
    (q : K ⟶ kernel h) [Epi q] :
    Epi (biprod.desc i (-(q ≫ kernel.ι h))) := by
  constructor
  intro Z f g hfg
  apply hom_ext_of_epi_over (q := q) (i := i)
  · simpa using (biprod.inl ≫= hfg)
  · simpa using (biprod.inr ≫= hfg)

private theorem pushedOutQuotient {U X Y Z : A}
    {i : U ⟶ Y} {p : U ⟶ X} {q : Y ⟶ Z} {m : X ⟶ Z}
    (sq : IsPushout i p q m) [Epi p] :
    ∃ w : (kernel.ι p ≫ i) ≫ q = 0, Nonempty (IsColimit (CokernelCofork.ofπ q w)) := by
  have w : (kernel.ι p ≫ i) ≫ q = 0 := by
    rw [Category.assoc, sq.w, kernel.condition_assoc, zero_comp]
  let hp : IsColimit (CokernelCofork.ofπ p (kernel.condition p)) :=
    Abelian.epiIsCokernelOfKernel (KernelFork.ofι (kernel.ι p) (kernel.condition p))
      (kernelIsKernel p)
  have : Epi q := sq.epi_inl_of_epi
  refine ⟨w, ⟨CokernelCofork.IsColimit.ofπ' q w (fun f hf => ?_)⟩⟩
  let a := CokernelCofork.IsColimit.desc' hp (i ≫ f) (by simpa only [Category.assoc] using hf)
  exact ⟨sq.desc f a.val a.property.symm, sq.inl_desc _ _ _⟩

private def pushoutCokernelRight {U X T R : A}
    {a : U ⟶ X} {j : U ⟶ T} {m : X ⟶ R} {t : T ⟶ R}
    {h : X ⟶ N} {hr : R ⟶ N} (sq : IsPushout a j m t)
    (hm : m ≫ hr = h) (ht : t ≫ hr = 0)
    (ha : a ≫ h = 0) (hh : IsColimit (CokernelCofork.ofπ h ha)) :
    IsColimit (CokernelCofork.ofπ hr ht) := by
  refine CokernelCofork.IsColimit.ofπ hr ht (fun f hf => ?_) ?_ ?_
  · exact (CokernelCofork.IsColimit.desc' hh (m ≫ f) (by rw [← Category.assoc, sq.w, Category.assoc, hf, comp_zero])).val
  · intro Z f hf
    apply sq.hom_ext
    · rw [← Category.assoc, hm]
      exact (CokernelCofork.IsColimit.desc' hh (m ≫ f) _).property
    · rw [← Category.assoc, ht, zero_comp, hf]
  · intro Z f hf g hg
    apply Cofork.IsColimit.hom_ext hh
    calc
      h ≫ g = m ≫ f := by rw [← hm, Category.assoc, hg]
      _ = _ := (CokernelCofork.IsColimit.desc' hh (m ≫ f) _).property.symm

private theorem epi_kernelLift_of_cokernel {X Y : A} {t : X ⟶ Y} {h : Y ⟶ N}
    {w : t ≫ h = 0} (hh : IsColimit (CokernelCofork.ofπ h w)) :
    Epi (kernel.lift h t w) := by
  let S := ShortComplex.mk t h w
  have hS : S.Exact := S.exact_of_g_is_cokernel hh
  have : Epi S.toCycles := hS.epi_toCycles
  have hc : S.toCycles ≫ S.cyclesIsoKernel.hom = kernel.lift h t w := by
    apply (cancel_mono (kernel.ι h)).1
    simp [S]
  rw [← hc]
  infer_instance


private abbrev KernelCommaOf (hB : IsStandard B) (T : KernelTarget P B) :=
  KernelComma P N E (kernelFunctor P N E hB) T

private def epiCompatibleSpan {X Y : Over P N E} {q : Y.obj ⟶ X.obj}
    (hq : E.AdmissibleEpi q) (w : q ≫ X.hom = Y.hom) : X ⟶ Y :=
  ofCompatibleSpan (QuillenCategory.epiSpan hq)
    (by change q ≫ X.hom = 𝟙 Y.obj ≫ Y.hom; rw [Category.id_comp, w])

private theorem compatibility_of_class {X Y : Over P N E} (f : X ⟶ Y)
    (S : QuillenCategory.Span E X.obj Y.obj) (hS : Specs.C03.spanClass S = f.val) :
    Compatible S := by
  obtain ⟨T, w, rfl⟩ := exists_compatibleSpan f
  have eq : ofSpan (X := ⟨X.obj⟩) (Y := ⟨Y.obj⟩) S = ofSpan T := hS
  obtain ⟨e, hl, hr⟩ := ofSpan_eq_iff.mp eq
  change S.l ≫ X.hom = S.r ≫ Y.hom
  rw [← hl, ← hr, Category.assoc, Category.assoc, w]

private theorem restrict_epi (hB : IsStandard B) {X Y : Over P N E}
    {p : Y.obj ⟶ X.obj} (hp : E.AdmissibleEpi p) (w : p ≫ X.hom = Y.hom) :
    ∃ hq : B.AdmissibleEpi (P.homMk (X := kernelObject Y) (Y := kernelObject X)
        (kernelAlong p w)),
      (kernelFunctor P N E hB).map (epiCompatibleSpan hp w) =
        ofSpan (QuillenCategory.epiSpan hq) := by
  have : Epi p := E.epi_of_admissibleEpi hp
  have : Epi (kernelAlong p w) := kernelAlong_epi p w
  have : Epi (P.homMk (X := kernelObject Y) (Y := kernelObject X) (kernelAlong p w)) :=
    P.ι.epi_of_epi_map (show Epi (kernelAlong p w) by infer_instance)
  let hq := standardEpi hB (P.homMk (X := kernelObject Y) (Y := kernelObject X) (kernelAlong p w))
  refine ⟨hq, ?_⟩
  change kernelMap hB (ofCompatibleSpan (QuillenCategory.epiSpan hp) _) = _
  rw [kernelMap_ofCompatibleSpan]
  symm
  apply restrictSpan_eq
  let e := kernelAlongIso (a := Y.hom) (b := p ≫ X.hom) (Iso.refl Y.obj) (by simpa using w)
  refine ⟨e, ?_, ?_⟩
  · change kernelAlong p w ≫ kernel.ι X.hom = e.hom ≫ kernel.ι (p ≫ X.hom) ≫ p
    simp [e, kernelAlongIso]
  · change 𝟙 _ ≫ kernel.ι Y.hom = e.hom ≫ kernel.ι (p ≫ X.hom) ≫ 𝟙 Y.obj
    simp [e, kernelAlongIso]

private theorem saturated_normalized (hB : IsStandard B) {T : KernelTarget P B}
    (x : KernelCommaOf (N := N) (E := E) hB T)
    (hx : rightSaturated (kernelFunctor P N E hB) T x) :
    ∃ (q : T.obj ⟶ kernelObject x.left.obj) (hq : B.AdmissibleEpi q),
      ofSpan (X := ⟨kernelObject x.left.obj⟩) (Y := T) (QuillenCategory.epiSpan hq) = x.hom := by
  obtain ⟨S, hs, he⟩ := hx
  obtain ⟨q, hq, _, h⟩ := normalization (X := ⟨kernelObject x.left.obj⟩) (Y := T) hB S
  exact ⟨q, hq, h.symm.trans he⟩

private structure ReflectionCandidate {T : KernelTarget P B} {X : EpicOver P N E}
    (S : QuillenCategory.Span B (kernelObject X.obj) T.obj) where
  Y : EpicOver P N E
  m : X.obj.obj ⟶ Y.obj.obj
  t : T.obj.obj ⟶ Y.obj.obj
  q : T.obj ⟶ kernelObject Y.obj
  mono_m : Mono m
  epi_q : Epi q
  over : m ≫ Y.obj.hom = X.obj.hom
  mark : q.hom ≫ kernel.ι Y.obj.hom = t
  push : IsPushout (S.l.hom ≫ kernel.ι X.obj.hom) S.r.hom m t

private def reflectionCandidate {T : KernelTarget P B} {X : EpicOver P N E}
    (S : QuillenCategory.Span B (kernelObject X.obj) T.obj) :
    ReflectionCandidate (X := X) S := by
  let a := S.l.hom ≫ kernel.ι X.obj.hom
  let j := S.r.hom
  let R := pushout a j
  let m : X.obj.obj ⟶ R := pushout.inl a j
  let t : T.obj.obj ⟶ R := pushout.inr a j
  let sq := IsPushout.of_hasPushout a j
  have : Epi X.obj.hom := X.property
  have : P.ι.PreservesEpimorphisms :=
    P.preservesEpimorphisms_ι_of_isNormalMonoCategory
  have : P.ι.PreservesMonomorphisms :=
    P.preservesMonomorphisms_ι_of_isNormalEpiCategory
  have : Epi S.l := B.epi_of_admissibleEpi S.wl
  have : Mono S.r := B.mono_of_admissibleMono S.wr
  have : Epi S.l.hom := inferInstanceAs (Epi (P.ι.map S.l))
  have : Mono j := inferInstanceAs (Mono (P.ι.map S.r))
  have : Mono m := inferInstanceAs (Mono (pushout.inl a j))
  have ha : a ≫ X.obj.hom = 0 := by simp [a]
  let h : R ⟶ N := sq.desc X.obj.hom 0 (by rw [ha, comp_zero])
  have hm : m ≫ h = X.obj.hom := sq.inl_desc _ _ _
  have ht : t ≫ h = 0 := sq.inr_desc _ _ _
  have : Epi h := epi_of_epi_fac hm
  have hac : IsColimit (CokernelCofork.ofπ X.obj.hom ha) :=
    isCokernelEpiComp (Abelian.epiIsCokernelOfKernel
      (KernelFork.ofι (kernel.ι X.obj.hom) (kernel.condition _)) (kernelIsKernel _)) S.l.hom rfl
  have htc := pushoutCokernelRight (t := t) sq hm ht ha hac
  let q := kernel.lift h t ht
  have : Epi q := epi_kernelLift_of_cokernel htc
  have hinv : IsIso ((SerreQuotient.s P).map h) :=
    (SerreQuotient.isIso_map_iff P h).2
      ⟨P.prop_of_epi q T.obj.property, P.prop_of_isZero (isZero_cokernel_of_epi h)⟩
  let Y : EpicOver P N E := ⟨⟨R, h, hinv⟩, ‹Epi h›⟩
  let qB : T.obj ⟶ kernelObject Y.obj := P.homMk q
  exact ⟨Y, m, t, qB, ‹Mono m›, P.ι.epi_of_epi_map (f := qB) ‹Epi q›, hm,
    kernel.lift_ι _ _ _, sq⟩

private def ReflectionCandidate.comma {T : KernelTarget P B} {X : EpicOver P N E}
    {S : QuillenCategory.Span B (kernelObject X.obj) T.obj} (R : ReflectionCandidate S)
    (hB : IsStandard B) : KernelCommaOf (N := N) (E := E) hB T := by
  have := R.epi_q
  exact CostructuredArrow.mk (Y := R.Y) (ofSpan (QuillenCategory.epiSpan (standardEpi hB R.q)))

private theorem ReflectionCandidate.saturated {T : KernelTarget P B} {X : EpicOver P N E}
    {S : QuillenCategory.Span B (kernelObject X.obj) T.obj} (R : ReflectionCandidate S)
    (hB : IsStandard B) : rightSaturated (kernelFunctor P N E hB) T (R.comma hB) := by
  have := R.epi_q
  exact ⟨QuillenCategory.epiSpan (standardEpi hB R.q), inferInstanceAs (IsIso (𝟙 T.obj)), rfl⟩

private def ReflectionCandidate.unit {T : KernelTarget P B}
    (hE : IsStandard E) (hB : IsStandard B)
    (x : KernelCommaOf (N := N) (E := E) hB T)
    {S : QuillenCategory.Span B (kernelObject x.left.obj) T.obj} (R : ReflectionCandidate S)
    (hs : ofSpan (X := ⟨kernelObject x.left.obj⟩) (Y := T) S = x.hom) :
    x ⟶ R.comma hB := by
  have := R.mono_m
  have := R.epi_q
  let hm := standardMono hE R.m
  let g : x.left ⟶ R.Y :=
    ⟨ofCompatibleSpan (graphSpan E R.m hm) (by
      change 𝟙 _ ≫ x.left.obj.hom = R.m ≫ R.Y.obj.hom
      rw [Category.id_comp, R.over])⟩
  refine CostructuredArrow.homMk g ?_
  change (kernelFunctor P N E hB).map g.hom ≫
    ofSpan (QuillenCategory.epiSpan (standardEpi hB R.q)) = x.hom
  rw [← hs, restrict_graph hB hm R.over]
  apply (comp_epiSpan_iff _ _ _).2
  have : Mono S.r := B.mono_of_admissibleMono S.wr
  have : P.ι.PreservesMonomorphisms :=
    P.preservesMonomorphisms_ι_of_isNormalEpiCategory
  have : Mono S.r.hom := inferInstanceAs (Mono (P.ι.map S.r))
  have pb := (isPullback_of_pushout_of_mono R.push.flip).flip
  rw [← R.mark] at pb
  have pb' := pb.of_right (by
    apply (cancel_mono (kernel.ι R.Y.obj.hom)).1
    rw [Category.assoc, Category.assoc, kernelAlong_ι, R.mark, ← Category.assoc]
    exact R.push.w) (kernelAlong_pullback R.m R.over)
  exact ⟨S.l, fullSubcategory_pullback pb', Category.comp_id _⟩


private theorem epiSpan_congr {C : Type*} [Category* C] [Preadditive C]
    [HasFiniteBiproducts C] {D : ExactStructure C} {X Y : QuillenCategory D}
    {p q : Y.obj ⟶ X.obj} (e : p = q) (hp : D.AdmissibleEpi p) (hq : D.AdmissibleEpi q) :
    ofSpan (X := X) (Y := Y) (QuillenCategory.epiSpan hp) =
      ofSpan (QuillenCategory.epiSpan hq) := by subst q; rfl

private theorem graph_comp_epi_iff {X Y Z : Over P N E}
    {m : X.obj ⟶ Y.obj} (hm : E.AdmissibleMono m) (wm : m ≫ Y.hom = X.hom)
    {q : Z.obj ⟶ Y.obj} (hq : E.AdmissibleEpi q) (wq : q ≫ Y.hom = Z.hom)
    (D : QuillenCategory.Span E X.obj Z.obj) (hD : Compatible D) :
    (ofCompatibleSpan (graphSpan E m hm)
      (by change 𝟙 _ ≫ X.hom = m ≫ Y.hom; rw [Category.id_comp, wm])) ≫
        epiCompatibleSpan hq wq = ofCompatibleSpan D hD ↔ IsPullback D.l D.r m q := by
  constructor
  · intro h
    have hv : ofSpan (X := ⟨X.obj⟩) (Y := ⟨Y.obj⟩) (graphSpan E m hm) ≫
        ofSpan (Y := ⟨Z.obj⟩) (QuillenCategory.epiSpan hq) = ofSpan D :=
      congrArg Subtype.val h
    obtain ⟨d, sq, hd⟩ := (comp_epiSpan_iff _ _ _).1 hv
    have el : d = D.l := (Category.comp_id _).symm.trans hd
    exact el ▸ sq
  · intro sq
    apply Subtype.ext
    exact (comp_epiSpan_iff (X := ⟨X.obj⟩) (Y := ⟨Y.obj⟩) (Z := ⟨Z.obj⟩)
      (graphSpan E m hm) D hq).2 ⟨D.l, sq, Category.comp_id _⟩

private theorem saturated_hom (hE : IsStandard E) (hB : IsStandard B)
    {T : KernelTarget P B} {x z : KernelCommaOf (N := N) (E := E) hB T}
    {p : T.obj ⟶ kernelObject x.left.obj} (hp : B.AdmissibleEpi p)
    {q : T.obj ⟶ kernelObject z.left.obj} (hq : B.AdmissibleEpi q)
    (hpx : ofSpan (X := ⟨kernelObject x.left.obj⟩) (Y := T) (QuillenCategory.epiSpan hp) = x.hom)
    (hqz : ofSpan (X := ⟨kernelObject z.left.obj⟩) (Y := T) (QuillenCategory.epiSpan hq) = z.hom)
    (g : x ⟶ z) :
    ∃ (r : z.left.obj.obj ⟶ x.left.obj.obj) (hr : E.AdmissibleEpi r)
      (wr : r ≫ x.left.obj.hom = z.left.obj.hom),
      g.left.hom = epiCompatibleSpan hr wr ∧ q.hom ≫ kernelAlong r wr = p.hom := by
  obtain ⟨D, hD, hd⟩ := exists_compatibleSpan g.left.hom
  have hw : ofSpan (X := ⟨kernelObject x.left.obj⟩) (Y := ⟨kernelObject z.left.obj⟩)
        (restrictSpan hB D hD) ≫ ofSpan (Y := T) (QuillenCategory.epiSpan hq) =
        ofSpan (QuillenCategory.epiSpan hp) := by
    have hw := CostructuredArrow.w g
    change (kernelFunctor P N E hB).map g.left.hom ≫ z.hom = x.hom at hw
    rw [← hd, ← hpx, ← hqz] at hw
    change kernelMap hB (ofCompatibleSpan D hD) ≫ _ = _ at hw
    rwa [kernelMap_ofCompatibleSpan] at hw
  have : Epi x.left.obj.hom := x.left.property
  have : Epi z.left.obj.hom := z.left.property
  have : IsIso D.r := rightIso_of_saturated_comp hB D hD hp hq hw
  obtain ⟨r, hr, _, he⟩ := normalization (X := ⟨x.left.obj.obj⟩) (Y := ⟨z.left.obj.obj⟩) hE D
  have wr' := compatibility_of_class g.left.hom (QuillenCategory.epiSpan hr)
    (he.symm.trans (congrArg Subtype.val hd))
  have wr : r ≫ x.left.obj.hom = z.left.obj.hom := wr'.trans (Category.id_comp _)
  have hg : g.left.hom = epiCompatibleSpan hr wr :=
    hd.symm.trans (Subtype.ext he)
  obtain ⟨hk, heq⟩ := restrict_epi hB hr wr
  refine ⟨r, hr, wr, hg, ?_⟩
  have hg' := CostructuredArrow.w g
  change (kernelFunctor P N E hB).map g.left.hom ≫ z.hom = x.hom at hg'
  rw [hg, heq, ← hqz, ← hpx, epiSpan_comp] at hg'
  exact congrArg (fun a => a.hom) (epiSpan_injective _ _ hg')

private theorem ReflectionCandidate.factor {T : KernelTarget P B}
    (hE : IsStandard E) (hB : IsStandard B)
    {x z : KernelCommaOf (N := N) (E := E) hB T}
    {S : QuillenCategory.Span B (kernelObject x.left.obj) T.obj} (R : ReflectionCandidate S)
    (hs : ofSpan (X := ⟨kernelObject x.left.obj⟩) (Y := T) S = x.hom)
    (hz : rightSaturated (kernelFunctor P N E hB) T z)
    (f : x ⟶ z) (D : QuillenCategory.Span E x.left.obj.obj z.left.obj.obj)
    (hd : Specs.C03.spanClass D = f.left.hom.val) :
    ∃ g : R.comma hB ⟶ z, R.unit hE hB x hs ≫ g = f ∧
      (∃ (q : z.left.obj.obj ⟶ R.Y.obj.obj) (hq : E.AdmissibleEpi q)
        (w : (kernel.ι D.l ≫ D.r) ≫ q = 0),
        Nonempty (IsColimit (CokernelCofork.ofπ q w)) ∧
        g.left.hom.val = Specs.C03.spanClass (QuillenCategory.epiSpan hq)) ∧
      (∀ g', R.unit hE hB x hs ≫ g' = f → g' = g) := by
  obtain ⟨p, hp, hpz⟩ := saturated_normalized hB z hz
  have hD := compatibility_of_class f.left.hom D hd
  have hf : f.left.hom = ofCompatibleSpan D hD := Subtype.ext hd.symm
  have hw := CostructuredArrow.w f
  change (kernelFunctor P N E hB).map f.left.hom ≫ z.hom = x.hom at hw
  rw [hf, ← hpz, ← hs] at hw
  change kernelMap hB (ofCompatibleSpan D hD) ≫ _ = _ at hw
  rw [kernelMap_ofCompatibleSpan] at hw
  obtain ⟨d, pull, hl⟩ := markingPullback hB D hD S hp hw
  let tz := p.hom ≫ kernel.ι z.left.obj.hom
  have : Epi x.left.obj.hom := x.left.property
  have : Epi z.left.obj.hom := z.left.property
  have : Epi D.l := E.epi_of_admissibleEpi D.wl
  have : Mono D.r := E.mono_of_admissibleMono D.wr
  have : Epi (D.r ≫ z.left.obj.hom) := hD ▸ (inferInstance : Epi (D.l ≫ x.left.obj.hom))
  have : Epi p := B.epi_of_admissibleEpi hp
  have : P.ι.PreservesEpimorphisms := P.preservesEpimorphisms_ι_of_isNormalMonoCategory
  have : Epi p.hom := inferInstanceAs (Epi (P.ι.map p))
  have : Epi (biprod.desc D.r (-tz)) := jointlyEpi_over p.hom
  have push : IsPushout d S.r.hom D.r tz := isPushout_of_pullback_of_epi pull
  have comp : d ≫ D.l ≫ R.m = S.r.hom ≫ R.t := by
    rw [← Category.assoc, hl]
    exact R.push.w
  let q := push.desc (D.l ≫ R.m) R.t comp
  have iq : D.r ≫ q = D.l ≫ R.m := push.inl_desc _ _ _
  have tq : tz ≫ q = R.t := push.inr_desc _ _ _
  have outer : IsPushout (d ≫ D.l) S.r.hom R.m (tz ≫ q) := by rw [hl, tq]; exact R.push
  have right : IsPushout D.l D.r R.m q :=
    outer.of_left iq.symm push
  have : Epi q := right.flip.epi_inl_of_epi
  have wq : q ≫ R.Y.obj.hom = z.left.obj.hom := by
    apply push.hom_ext
    · rw [← Category.assoc, iq, Category.assoc, R.over]
      exact hD
    · rw [← Category.assoc, tq, ← R.mark]
      simp [tz]
  let hq := standardEpi hE q
  let ge : (R.comma hB).left ⟶ z.left := ⟨epiCompatibleSpan hq wq⟩
  obtain ⟨hk, hkq⟩ := restrict_epi hB hq wq
  have := R.epi_q
  have mq : p ≫ P.homMk (Y := kernelObject R.Y.obj) (kernelAlong q wq) = R.q := by
    apply P.ι.map_injective
    change p.hom ≫ kernelAlong q wq = R.q.hom
    apply (cancel_mono (kernel.ι R.Y.obj.hom)).1
    rw [Category.assoc, kernelAlong_ι, ← Category.assoc, R.mark]
    exact tq
  have triangle : ((Specs.D04EpiKernel.epic P N E).ι ⋙ kernelFunctor P N E hB).map ge ≫
        z.hom = (R.comma hB).hom := by
    change (kernelFunctor P N E hB).map (epiCompatibleSpan hq wq) ≫ z.hom =
      ofSpan (QuillenCategory.epiSpan (standardEpi hB R.q))
    rw [hkq, ← hpz, epiSpan_comp]
    exact epiSpan_congr mq _ _
  let g := CostructuredArrow.homMk ge triangle
  have := R.mono_m
  let hm := standardMono hE R.m
  have hwm : Compatible (X := x.left.obj) (Y := R.Y.obj) (graphSpan E R.m hm) := by
    change 𝟙 _ ≫ x.left.obj.hom = R.m ≫ R.Y.obj.hom
    rw [Category.id_comp, R.over]
  have hg : R.unit hE hB x hs ≫ g = f := by
    apply CostructuredArrow.hom_ext
    apply (Specs.D04EpiKernel.epic P N E).ι.map_injective
    change ofCompatibleSpan (graphSpan E R.m hm) hwm ≫ epiCompatibleSpan hq wq = f.left.hom
    rw [hf]
    exact (graph_comp_epi_iff hm R.over hq wq D hD).2
      (isPullback_of_pushout_of_mono right.flip).flip
  obtain ⟨wzero, hzero⟩ := pushedOutQuotient right.flip
  refine ⟨g, hg, ⟨q, hq, wzero, hzero, rfl⟩, ?_⟩
  intro g' hg'
  obtain ⟨r, hr, wr, he, hrq⟩ :=
    saturated_hom hE hB (standardEpi hB R.q) hp rfl hpz g'
  have hi : D.r ≫ r = D.l ≫ R.m := by
    have eq := congrArg (fun a => a.left.hom) hg'
    change ofCompatibleSpan (graphSpan E R.m hm) hwm ≫ g'.left.hom = f.left.hom at eq
    rw [he, hf] at eq
    exact ((graph_comp_epi_iff hm R.over hr wr D hD).1 eq).w.symm
  have ht : tz ≫ r = R.t := by
    rw [Category.assoc, ← kernelAlong_ι r wr, ← Category.assoc, hrq]
    exact R.mark
  have er : r = q := push.hom_ext (hi.trans iq.symm) (ht.trans tq.symm)
  apply CostructuredArrow.hom_ext
  apply (Specs.D04EpiKernel.epic P N E).ι.map_injective
  change g'.left.hom = epiCompatibleSpan hq wq
  rw [he]
  subst r
  rfl


private theorem ReflectionCandidate.layerPushout {T : KernelTarget P B} {X : EpicOver P N E}
    {S : QuillenCategory.Span B (kernelObject X.obj) T.obj} (R : ReflectionCandidate S) :
    ∃ (Q : A) (v : T.obj.obj ⟶ Q) (k : kernel X.obj.hom ⟶ Q) (n : Q ⟶ R.Y.obj.obj),
      (∃ w : (kernel.ι S.l.hom ≫ S.r.hom) ≫ v = 0,
        Nonempty (IsColimit (CokernelCofork.ofπ v w))) ∧
      IsPushout S.r.hom S.l.hom v k ∧ Mono k ∧
      IsPushout (kernel.ι X.obj.hom) k R.m n ∧ v ≫ n = R.t := by
  have : P.ι.PreservesEpimorphisms := P.preservesEpimorphisms_ι_of_isNormalMonoCategory
  have : P.ι.PreservesMonomorphisms := P.preservesMonomorphisms_ι_of_isNormalEpiCategory
  have : Epi S.l := B.epi_of_admissibleEpi S.wl
  have : Mono S.r := B.mono_of_admissibleMono S.wr
  have : Epi S.l.hom := inferInstanceAs (Epi (P.ι.map S.l))
  have : Mono S.r.hom := inferInstanceAs (Mono (P.ι.map S.r))
  let sq := IsPushout.of_hasPushout S.r.hom S.l.hom
  have hs : S.r.hom ≫ R.t = S.l.hom ≫ kernel.ι X.obj.hom ≫ R.m := by
    rw [← Category.assoc, R.push.w]
  let n := sq.desc R.t (kernel.ι X.obj.hom ≫ R.m) hs
  have hv := sq.inl_desc R.t (kernel.ι X.obj.hom ≫ R.m) hs
  have hk := sq.inr_desc R.t (kernel.ι X.obj.hom ≫ R.m) hs
  have outer : IsPushout (S.l.hom ≫ kernel.ι X.obj.hom) S.r.hom R.m
      (pushout.inl S.r.hom S.l.hom ≫ n) := by
    rw [hv]
    exact R.push
  exact ⟨_, _, _, n, pushedOutQuotient sq, sq, inferInstance, outer.of_left hk.symm sq.flip, hv⟩

private theorem kernelReflection (hE : IsStandard E) (hB : IsStandard B)
    (T : KernelTarget P B) :
    HasKernelReflection (kernelFunctor P N E hB) (fun _ => rfl) T := by
  intro x S hS
  have hs : ofSpan (X := ⟨kernelObject x.left.obj⟩) (Y := T) S = x.hom := by
    exact hS.trans (Category.id_comp _)
  let R := reflectionCandidate S
  have := R.mono_m
  have := R.epi_q
  let hm := standardMono hE R.m
  let hq := standardEpi hB R.q
  refine ⟨R.comma hB, R.unit hE hB x hs, R.m, R.t, R.push, R.layerPushout, R.saturated hB,
    ⟨hm, rfl⟩, ⟨R.q, hq, rfl, ?_⟩, ?_⟩
  · change R.q.hom ≫ 𝟙 _ ≫ kernel.ι R.Y.obj.hom = R.t
    rw [Category.id_comp]
    exact R.mark
  · intro z hz f
    obtain ⟨D, _, hd⟩ := exists_compatibleSpan f.left.hom
    obtain ⟨g, h, _, uniq⟩ := R.factor hE hB hs hz f D (congrArg Subtype.val hd)
    refine ⟨⟨g, h, uniq⟩, ?_⟩
    intro g' hg' D' hd'
    obtain ⟨g'', hg'', hquot, uniq'⟩ := R.factor hE hB hs hz f D' hd'
    exact (uniq' g' hg').symm ▸ hquot

private theorem saturatedInitial (hE : IsStandard E) (hB : IsStandard B)
    (T : KernelTarget P B) :
    HasSaturatedInitial (kernelFunctor P N E hB) T := by
  classical
  let X : EpicOver P N E := identityEpicOver
  have hzA : IsZero (kernel X.obj.hom) := isZero_kernel_of_mono (𝟙 N)
  have hzB : IsZero (kernelObject X.obj) := by
    constructor
    · intro Y
      exact ⟨{ default := 0, uniq := fun f => P.ι.map_injective (hzA.eq_of_src _ _) }⟩
    · intro Y
      exact ⟨{ default := 0, uniq := fun f => P.ι.map_injective (hzA.eq_of_tgt _ _) }⟩
  have : Epi (0 : T.obj ⟶ kernelObject X.obj) := hzB.epi _
  let hp := standardEpi hB (0 : T.obj ⟶ kernelObject X.obj)
  let x : KernelCommaOf (N := N) (E := E) hB T :=
    CostructuredArrow.mk (Y := X) (ofSpan (QuillenCategory.epiSpan hp))
  let x' : (rightSaturated (kernelFunctor P N E hB) T).FullSubcategory :=
    ⟨x, ⟨QuillenCategory.epiSpan hp, inferInstanceAs (IsIso (𝟙 T.obj)), rfl⟩⟩
  refine ⟨x', rfl, ⟨hp, rfl⟩, ⟨?_⟩⟩
  have arrows (z : (rightSaturated (kernelFunctor P N E hB) T).FullSubcategory) :
      ∃ g : x ⟶ z.obj, ∀ g' : x ⟶ z.obj, g' = g := by
    obtain ⟨q, hq, hqz⟩ := saturated_normalized hB z.obj z.property
    have hepi : Epi z.obj.left.obj.hom := z.obj.left.property
    let hr := standardEpi hE z.obj.left.obj.hom
    have wr : z.obj.left.obj.hom ≫ X.obj.hom = z.obj.left.obj.hom := Category.comp_id _
    let ge : x.left ⟶ z.obj.left := ⟨epiCompatibleSpan hr wr⟩
    obtain ⟨hk, hkq⟩ := restrict_epi (X := X.obj) (Y := z.obj.left.obj) hB hr wr
    have triangle : ((epic P N E).ι ⋙ kernelFunctor P N E hB).map ge ≫ z.obj.hom =
        x.hom := by
      change (kernelFunctor P N E hB).map (epiCompatibleSpan hr wr) ≫ z.obj.hom =
        ofSpan (QuillenCategory.epiSpan hp)
      rw [hkq, ← hqz, epiSpan_comp]
      exact epiSpan_congr (hzB.eq_of_tgt _ _) _ _
    let g := CostructuredArrow.homMk ge triangle
    refine ⟨g, fun g' => ?_⟩
    obtain ⟨r, hr', wr', he, _⟩ := saturated_hom hE hB hp hq rfl hqz g'
    have e : r = z.obj.left.obj.hom := (Category.comp_id _).symm.trans wr'
    apply CostructuredArrow.hom_ext
    apply (epic P N E).ι.map_injective
    change g'.left.hom = epiCompatibleSpan hr wr
    rw [he]
    subst r
    rfl
  exact IsInitial.ofUniqueHom (fun z => ⟨(arrows z).choose⟩)
    (fun z g => (rightSaturated (kernelFunctor P N E hB) T).ι.map_injective
      ((arrows z).choose_spec g.hom))

theorem kernelCommaReflection : Specs.D04EpiKernel.KernelCommaReflection.{u,v} := by
  intro A _ _ P _ N E B hE hB F hF
  have h := kernelFunctor_unique (hB := hB) hF
  subst F
  exact ⟨(fun _ => by rfl), fun T => ⟨kernelReflection hE hB T, saturatedInitial hE hB T⟩⟩


private structure UniversalArrow {C : Type u} [Category.{v} C]
    (Q : ObjectProperty C) (x : C) where
  target : Q.FullSubcategory
  unit : x ⟶ target.obj
  universal : ∀ (y : Q.FullSubcategory) (f : x ⟶ y.obj),
    ∃! g : target.obj ⟶ y.obj, unit ≫ g = f

private def UniversalArrow.lift {C : Type u} [Category.{v} C]
    {Q : ObjectProperty C} {x : C} (r : UniversalArrow Q x)
    (y : Q.FullSubcategory) (f : x ⟶ y.obj) : r.target.obj ⟶ y.obj :=
  (r.universal y f).choose

@[reassoc]
private theorem UniversalArrow.fac {C : Type u} [Category.{v} C]
    {Q : ObjectProperty C} {x : C} (r : UniversalArrow Q x)
    (y : Q.FullSubcategory) (f : x ⟶ y.obj) : r.unit ≫ r.lift y f = f :=
  (r.universal y f).choose_spec.1

private theorem UniversalArrow.hom_ext {C : Type u} [Category.{v} C]
    {Q : ObjectProperty C} {x : C} (r : UniversalArrow Q x)
    {y : Q.FullSubcategory} {f g : r.target.obj ⟶ y.obj}
    (h : r.unit ≫ f = r.unit ≫ g) : f = g :=
  ((r.universal y (r.unit ≫ f)).choose_spec.2 f rfl).trans
    ((r.universal y (r.unit ≫ f)).choose_spec.2 g h.symm).symm

private def reflector {C : Type u} [Category.{v} C] {Q : ObjectProperty C}
    (r : ∀ x, UniversalArrow Q x) : C ⥤ Q.FullSubcategory where
  obj x := (r x).target
  map {x y} f := ⟨(r x).lift _ (f ≫ (r y).unit)⟩
  map_id x := by
    apply Q.ι.map_injective
    change (r x).lift _ _ = 𝟙 _
    apply (r x).hom_ext
    rw [UniversalArrow.fac, Category.id_comp, Category.comp_id]
  map_comp {x y z} f g := by
    apply Q.ι.map_injective
    change (r x).lift _ ((f ≫ g) ≫ (r z).unit) =
      (r x).lift _ (f ≫ (r y).unit) ≫ (r y).lift _ (g ≫ (r z).unit)
    apply (r x).hom_ext
    simp only [Category.assoc, UniversalArrow.fac, UniversalArrow.fac_assoc]

private def reflectorUnit {C : Type u} [Category.{v} C] {Q : ObjectProperty C}
    (r : ∀ x, UniversalArrow Q x) : 𝟭 C ⟶ reflector r ⋙ Q.ι where
  app x := (r x).unit
  naturality x y f := by
    change f ≫ (r y).unit = (r x).unit ≫ (r x).lift _ (f ≫ (r y).unit)
    exact ((r x).fac _ _).symm

open TopologyModelSpec (classifyingSpace classifyingVertex IsWeakEquivalence)
open private classifyingMap from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization
open private contractible_of_factorization from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.QuillenA

private theorem kernelCommaContractible {A : Type u} [SmallCategory A] [Abelian A]
    {P : ObjectProperty A} [P.IsSerreClass] {N : A} {E : ExactStructure A}
    {B : ExactStructure P.FullSubcategory} (hE : IsStandard E) (hB : IsStandard B)
    (T : KernelTarget P B) :
    ContractibleSpace (classifyingSpace.obj (Cat.of (KernelCommaOf (N := N) (E := E) hB T))) := by
  let Q := rightSaturated (kernelFunctor P N E hB) T
  have hR := kernelReflection (N := N) hE hB T
  have hR' (x : KernelCommaOf (N := N) (E := E) hB T) : Nonempty (UniversalArrow Q x) := by
    obtain ⟨S, hS⟩ := QuillenCategory.exists_span x.hom
    obtain ⟨y, η, _, _, _, _, hy, _, _, h⟩ := hR x S (hS.trans (Category.id_comp _).symm)
    exact ⟨⟨⟨y, hy⟩, η, fun z f => (h z.obj z.property f).1⟩⟩
  let r := fun x => (hR' x).some
  obtain ⟨i, _, _, ⟨hi⟩⟩ := saturatedInitial (N := N) hE hB T
  have hc : ContractibleSpace (classifyingSpace.obj (Cat.of Q.FullSubcategory)) :=
    (contractible_iff_id_nullhomotopic _).2
      ⟨classifyingVertex i, Topology.classifyingInitialContraction hi⟩
  exact contractible_of_factorization (reflector r) Q.ι hc
    (Topology.classifyingNatTrans (reflectorUnit r))

/-- The restriction of the kernel functor to epimorphisms induces a weak equivalence. -/
theorem epicKernelComparison : Specs.D04EpiKernel.EpicKernelComparison.{u} := by
  intro A _ _ P _ N E B hE hB F hF
  have h := kernelFunctor_unique (hB := hB) hF
  subst F
  exact QuillenA.costructuredArrowCriterion ((epic P N E).ι ⋙ kernelFunctor P N E hB)
    (kernelCommaContractible (N := N) hE hB)

end KTheoryFoundations.SerreEpicKernelComparison
