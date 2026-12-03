import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Localization.SerreKernelComparison
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Homotopy.QuillenB
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Localization.SerreEpicKernelComparison
import Mathlib.CategoryTheory.Adjunction.Comma

import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.QuillenB
/-! The comparison for all markings inverted by the Serre quotient, conditional on
Quillen's classifying-space fiber criterion. -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty

universe u

noncomputable section

namespace KTheoryFoundations.SerreKernelComparison

open Specs.D04EpiKernel (Over EpicOver epic IsStandard Compatible kernelObject)
open Specs.D04AllKernel (postcompose)
open SerreEpicKernelComparison (kernelFunctor ofCompatibleSpan exists_compatibleSpan
  restrictSpan kernelMap_ofCompatibleSpan)
open QuillenCategory (ofSpan ofSpan_eq_iff comp_of_pullback spanOfPullback)
open TopologyModelSpec (IsWeakEquivalence)
open KTheoryFoundations.Topology (whiteheadCompatibility)
open P202.Topology (weakHomotopyEquivalence_comp weakHomotopyEquivalence_of_comp)

open private kernelAlong kernelAlong_ι kernelAlong_pullback
  graphSpan standardMono fullSubcategory_pullback
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Localization.SerreEpicKernelComparison
open private classifyingMap classifyingMap_comp classifyingMap_id
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization
open private weakClassifyingRetraction weak_of_retraction weak_of_homotopic
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.QuillenA

open private weakEquivalence_of_homotopyInverse weak_cancel_left
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.BisimplicialRealization

attribute [local instance] Abelian.hasFiniteBiproducts Specs.D04EpiKernel.serreFiniteProducts

set_option backward.isDefEq.respectTransparency false

section Kernels

variable {A : Type u} [SmallCategory A] [Abelian A]
variable {P : ObjectProperty A} [P.IsSerreClass] {N N' : A}
variable {E : ExactStructure A} {B : ExactStructure P.FullSubcategory}

/-- The inclusion of a kernel into the kernel after postcomposition. -/
private def kernelInclusion {M : A} (h : M ⟶ N) (g : N ⟶ N') :
    kernel h ⟶ kernel (h ≫ g) :=
  kernel.lift _ (kernel.ι h) (by simp [← Category.assoc])

@[reassoc (attr := simp)]
private theorem kernelInclusion_ι {M : A} (h : M ⟶ N) (g : N ⟶ N') :
    kernelInclusion h g ≫ kernel.ι (h ≫ g) = kernel.ι h := by simp [kernelInclusion]

private instance {M : A} (h : M ⟶ N) (g : N ⟶ N') :
    Mono (kernelInclusion h g) :=
  mono_of_mono_fac (kernelInclusion_ι h g)

/-- Postcomposition induces the graph of each natural inclusion on kernels. -/
private def kernelInclusionNat (hB : IsStandard B) (g : N ⟶ N')
    (hg : IsIso ((SerreQuotient.s P).map g)) :
    kernelFunctor P N E hB ⟶ postcompose E g hg ⋙ kernelFunctor P N' E hB where
  app X := by
    let i : kernelObject X ⟶ kernelObject ((postcompose E g hg).obj X) :=
      P.homMk (kernelInclusion X.hom g)
    have : Mono i := P.ι.mono_of_mono_map (f := i)
      (inferInstanceAs (Mono (kernelInclusion X.hom g)))
    exact ofSpan (graphSpan B i (standardMono hB i))
  naturality {X Y} f := by
    obtain ⟨S, hw, rfl⟩ := exists_compatibleSpan f
    let G := postcompose (P := P) E g hg
    have hw' : Compatible (X := G.obj X) (Y := G.obj Y) S := by
      change S.l ≫ (X.hom ≫ g) = S.r ≫ (Y.hom ≫ g)
      rw [← Category.assoc, ← Category.assoc, show S.l ≫ X.hom = S.r ≫ Y.hom from hw]
    let L := restrictSpan hB S hw
    let R := restrictSpan hB (X := G.obj X) (Y := G.obj Y) S hw'
    let iX : kernelObject X ⟶ kernelObject (G.obj X) := P.homMk (kernelInclusion X.hom g)
    let iY : kernelObject Y ⟶ kernelObject (G.obj Y) := P.homMk (kernelInclusion Y.hom g)
    have : Mono iX := P.ι.mono_of_mono_map (f := iX) (by
      change Mono (kernelInclusion X.hom g)
      infer_instance)
    have : Mono iY := P.ι.mono_of_mono_map (f := iY) (by
      change Mono (kernelInclusion Y.hom g)
      infer_instance)
    let RX := graphSpan B iX (standardMono hB iX)
    let RY := graphSpan B iY (standardMono hB iY)
    change (kernelFunctor P N E hB).map (ofCompatibleSpan S hw) ≫ ofSpan RY =
      ofSpan RX ≫ (kernelFunctor P N' E hB).map (ofCompatibleSpan (X := G.obj X) (Y := G.obj Y) S hw')
    rw [show (kernelFunctor P N E hB).map (ofCompatibleSpan S hw) =
        ofSpan L from kernelMap_ofCompatibleSpan hB S hw,
      show (kernelFunctor P N' E hB).map (ofCompatibleSpan (X := G.obj X) (Y := G.obj Y) S hw') =
        ofSpan R from kernelMap_ofCompatibleSpan hB (X := G.obj X) (Y := G.obj Y) S hw']
    let a : L.apex ⟶ R.apex := P.homMk
      (kernel.lift (S.l ≫ (X.hom ≫ g)) (kernel.ι (S.l ≫ X.hom)) (by
        rw [← Category.assoc S.l, ← Category.assoc, kernel.condition, zero_comp]))
    have ha : a.hom ≫ kernel.ι (S.l ≫ (X.hom ≫ g)) = kernel.ι (S.l ≫ X.hom) := by
      simp [a]
    have sq : IsPullback L.l a RX.r R.l := by
      apply fullSubcategory_pullback
      change IsPullback (kernelAlong (b := X.hom) S.l rfl) a.hom
        (kernelInclusion X.hom g) (kernelAlong (b := X.hom ≫ g) S.l rfl)
      apply IsPullback.of_bot (t := (kernelAlong_pullback (b := X.hom ≫ g) S.l rfl).flip)
      · simpa only [ha, kernelInclusion_ι] using (kernelAlong_pullback (b := X.hom) S.l rfl).flip
      · apply (cancel_mono (kernel.ι (X.hom ≫ g))).1
        simp only [Category.assoc, kernelInclusion_ι, kernelAlong_ι, ← Category.assoc a.hom, ha]
    rw [comp_of_pullback L RY (IsPullback.of_id_fst (f := L.r)), comp_of_pullback RX R sq]
    apply ofSpan_eq_iff.mpr
    refine ⟨Iso.refl _, ?_, ?_⟩
    · change 𝟙 _ ≫ (L.l ≫ 𝟙 _) = 𝟙 _ ≫ L.l
      simp
    · simp only [Iso.refl_hom, Category.id_comp]
      apply P.ι.map_injective
      change a.hom ≫ R.r.hom = L.r.hom ≫ iY.hom
      apply (cancel_mono (kernel.ι (Y.hom ≫ g))).1
      have w' : S.r ≫ (Y.hom ≫ g) = S.l ≫ (X.hom ≫ g) := hw'.symm
      change (a.hom ≫ kernelAlong S.r w') ≫ kernel.ι (Y.hom ≫ g) =
        (kernelAlong S.r hw.symm ≫ kernelInclusion Y.hom g) ≫ kernel.ι (Y.hom ≫ g)
      rw [Category.assoc, Category.assoc, kernelAlong_ι S.r w', kernelInclusion_ι,
        kernelAlong_ι S.r hw.symm, ← Category.assoc a.hom, ha]

end Kernels

section Images

variable {A : Type u} [SmallCategory A] [Abelian A]
variable {P : ObjectProperty A} [P.IsSerreClass] {N J : A}
variable {E : ExactStructure A}

/-- Subobjects with Serre cokernel, represented by the equivalent condition that the
quotient inverts their inclusion. -/
private abbrev ImagePoset (P : ObjectProperty A) [P.IsSerreClass] (N : A) :=
  {I : Subobject N // IsIso ((SerreQuotient.s P).map I.arrow)}

private def topImage (P : ObjectProperty A) [P.IsSerreClass] (N : A) : ImagePoset P N :=
  ⟨⊤, inferInstance⟩

attribute [local instance] strongEpi_of_epi

private def markingImage (X : Over P N E) : ImagePoset P N := by
  let e := factorThruImageSubobject X.hom
  let i := (imageSubobject X.hom).arrow
  let F := SerreQuotient.s P
  have : Epi (F.map e) := inferInstance
  have : Mono (F.map i) := inferInstance
  have : IsIso (F.map e ≫ F.map i) := by
    rw [← F.map_comp, imageSubobject_arrow_comp]
    exact X.inverted
  have : Epi (F.map i) := epi_of_epi (F.map e) _
  exact ⟨imageSubobject X.hom, isIso_of_mono_of_epi _⟩

private theorem markingImage_le {X Y : Over P N E} (f : X ⟶ Y) :
    markingImage X ≤ markingImage Y := by
  obtain ⟨S, hw, rfl⟩ := exists_compatibleSpan f
  have : Epi S.l := E.epi_of_admissibleEpi S.wl
  change imageSubobject X.hom ≤ imageSubobject Y.hom
  calc
    imageSubobject X.hom = imageSubobject (S.l ≫ X.hom) :=
      by
        rw [← Subobject.mk_eq_imageSubobject_of_mono
          (S.l ≫ factorThruImageSubobject X.hom) (imageSubobject X.hom).arrow (by simp),
          Subobject.mk_arrow]
    _ = imageSubobject (S.r ≫ Y.hom) := by
      rw [show S.l ≫ X.hom = S.r ≫ Y.hom from hw]
    _ ≤ imageSubobject Y.hom := imageSubobject_comp_le S.r Y.hom

private def imageFunctor (P : ObjectProperty A) [P.IsSerreClass] (N : A)
    (E : ExactStructure A) : Over P N E ⥤ ImagePoset P N where
  obj := markingImage
  map f := homOfLE (markingImage_le f)

private abbrev ImageComma (I : ImagePoset P N) :=
  StructuredArrow I (imageFunctor P N E)

/-- Composition with the graph span of a monomorphism composes only the right leg. -/
private theorem comp_graphSpan {C : Type u} [SmallCategory C] [Abelian C]
    {D : ExactStructure C} {X Y Z : QuillenCategory D}
    (S : QuillenCategory.Span D X.obj Y.obj) {m : Y.obj ⟶ Z.obj} (hm : D.AdmissibleMono m) :
    ofSpan S ≫ ofSpan (graphSpan D m hm) =
      ofSpan ⟨S.apex, S.l, S.r ≫ m, S.wl, D.admissibleMono_comp S.wr hm⟩ := by
  rw [comp_of_pullback S (graphSpan D m hm) (IsPullback.of_id_fst (f := S.r))]
  exact ofSpan_eq_iff.mpr ⟨Iso.refl _, by simp [spanOfPullback], by simp [spanOfPullback, graphSpan]⟩

/-- The projection to the smaller marking target is inverted by the quotient. -/
private abbrev pullbackMarking (j : J ⟶ N) (X : Over P N E) : Over P J E where
  obj := pullback X.hom j
  hom := pullback.snd X.hom j
  inverted := by
    let F := SerreQuotient.s P
    have := X.inverted
    exact ((IsPullback.of_hasPullback X.hom j).map F).isIso_snd_of_isIso

private theorem pullbackMarking_epi (I : ImagePoset P N) {X : Over P N E}
    (h : I ≤ markingImage X) : Epi (pullbackMarking I.val.arrow X).hom := by
  let e := factorThruImageSubobject X.hom
  let m := (imageSubobject X.hom).arrow
  let d := Subobject.ofLE I.val (imageSubobject X.hom) h
  have hm : d ≫ m = I.val.arrow := Subobject.ofLE_arrow _
  have he : e ≫ m = X.hom := imageSubobject_arrow_comp _
  have sq : IsPullback (pullback.fst X.hom I.val.arrow) (pullback.snd X.hom I.val.arrow) e d := by
    apply IsPullback.mk'
    · apply (cancel_mono m).1
      rw [Category.assoc, Category.assoc, he, hm, pullback.condition]
    · intro T x y hxy hxz
      exact pullback.hom_ext hxy hxz
    · intro T x y hxy
      have w : x ≫ X.hom = y ≫ I.val.arrow := by
        rw [← he, ← hm, ← Category.assoc, ← Category.assoc, hxy]
      exact ⟨pullback.lift x y w, by simp, by simp⟩
  exact Abelian.epi_snd_of_isLimit e d sq.isLimit

private abbrev epicInImageComma (I : ImagePoset P N) :
    EpicOver P I.val E ⥤ ImageComma (E := E) I := by
  let G := postcompose (P := P) E I.val.arrow I.property
  refine
    { obj X := StructuredArrow.mk (Y := G.obj X.obj) (homOfLE ?_)
      map f := StructuredArrow.homMk (G.map f.hom) (Subsingleton.elim _ _)
      map_id X := StructuredArrow.hom_ext _ _ (G.map_id X.obj)
      map_comp f g := StructuredArrow.hom_ext _ _ (G.map_comp f.hom g.hom) }
  have : Epi X.obj.hom := X.property
  change I.val ≤ imageSubobject (X.obj.hom ≫ I.val.arrow)
  rw [imageSubobject_comp_of_strongEpi, imageSubobject_mono, Subobject.mk_arrow]

private abbrev pullbackEpic (I : ImagePoset P N) (X : ImageComma (E := E) I) :
    EpicOver P I.val E :=
  ⟨pullbackMarking I.val.arrow X.right, pullbackMarking_epi I (leOfHom X.hom)⟩

private def pullbackCounit (hE : IsStandard E) (I : ImagePoset P N) (X : ImageComma (E := E) I) :
    (epicInImageComma I).obj (pullbackEpic I X) ⟶ X := by
  let j := I.val.arrow
  let i := pullback.fst X.right.hom j
  letI : Mono i := inferInstanceAs (Mono (pullback.fst X.right.hom j))
  refine StructuredArrow.homMk (ofCompatibleSpan (graphSpan E i (standardMono hE i)) ?_)
    (Subsingleton.elim _ _)
  change 𝟙 _ ≫ (pullback.snd X.right.hom j ≫ j) = i ≫ X.right.hom
  rw [Category.id_comp, pullback.condition]

private theorem pullbackCounit_fac (hE : IsStandard E) (I : ImagePoset P N)
    (X : ImageComma (E := E) I) (T : EpicOver P I.val E)
    (f : (epicInImageComma I).obj T ⟶ X) :
    ∃ l : T ⟶ pullbackEpic I X,
      (epicInImageComma I).map l ≫ pullbackCounit hE I X = f := by
  obtain ⟨S, hw, hf⟩ := exists_compatibleSpan f.right
  let j := I.val.arrow
  have w : S.r ≫ X.right.hom = (S.l ≫ T.obj.hom) ≫ j := by
    rw [Category.assoc]
    exact hw.symm
  let m := pullback.lift S.r (S.l ≫ T.obj.hom) w
  have hm : m ≫ pullback.fst X.right.hom j = S.r := pullback.lift_fst _ _ _
  have : Mono S.r := E.mono_of_admissibleMono S.wr
  have : Mono m := mono_of_mono_fac hm
  let L : QuillenCategory.Span E T.obj.obj (pullbackEpic I X).obj.obj :=
    ⟨S.apex, S.l, m, S.wl, standardMono hE m⟩
  have hL : Compatible (X := T.obj) (Y := (pullbackEpic I X).obj) L :=
    (pullback.lift_snd _ _ _).symm
  refine ⟨ObjectProperty.homMk (ofCompatibleSpan L hL), ?_⟩
  apply StructuredArrow.hom_ext
  apply Subtype.ext
  have hh := congrArg Subtype.val hf
  change ofSpan (X := ⟨T.obj.obj⟩) (Y := ⟨(pullbackEpic I X).obj.obj⟩) L ≫
    ofSpan (Y := ⟨X.right.obj⟩)
      (graphSpan E (pullback.fst X.right.hom j) _) = f.right.val
  rw [comp_graphSpan, ← hh]
  exact ofSpan_eq_iff.mpr ⟨Iso.refl _, Category.id_comp _, by simpa using hm.symm⟩

private theorem pullbackCounit_cancel (hE : IsStandard E) (I : ImagePoset P N)
    (X : ImageComma (E := E) I) (T : EpicOver P I.val E)
    {f g : T ⟶ pullbackEpic I X}
    (w : (epicInImageComma I).map f ≫ pullbackCounit hE I X =
         (epicInImageComma I).map g ≫ pullbackCounit hE I X) : f = g := by
  obtain ⟨S, hwS, hf⟩ := exists_compatibleSpan f.hom
  obtain ⟨R, hwR, hg⟩ := exists_compatibleSpan g.hom
  let j := I.val.arrow
  let i := pullback.fst X.right.hom j
  have : Mono i := inferInstanceAs (Mono (pullback.fst X.right.hom j))
  let G := graphSpan E i (standardMono hE i)
  have h' : ofSpan (X := ⟨T.obj.obj⟩) (Y := ⟨(pullbackEpic I X).obj.obj⟩) S ≫
    ofSpan (Y := ⟨X.right.obj⟩) G =
    ofSpan (X := ⟨T.obj.obj⟩) (Y := ⟨(pullbackEpic I X).obj.obj⟩) R ≫
    ofSpan (Y := ⟨X.right.obj⟩) G := by
    have h₁ := congrArg Subtype.val hf
    have h₂ := congrArg Subtype.val hg
    change ofSpan (X := ⟨T.obj.obj⟩) (Y := ⟨(pullbackEpic I X).obj.obj⟩) S = f.hom.val at h₁
    change ofSpan (X := ⟨T.obj.obj⟩) (Y := ⟨(pullbackEpic I X).obj.obj⟩) R = g.hom.val at h₂
    rw [h₁, h₂]
    exact congrArg (fun a => a.right.val) w
  rw [comp_graphSpan, comp_graphSpan] at h'
  obtain ⟨e, hl, hr⟩ := ofSpan_eq_iff.mp h'
  apply ObjectProperty.hom_ext
  rw [← hf, ← hg]
  apply Subtype.ext
  exact ofSpan_eq_iff.mpr ⟨e, hl, (cancel_mono i).1 (by simpa [Category.assoc] using hr)⟩

private abbrev epicInImageCommaAdjoint (hE : IsStandard E) (I : ImagePoset P N) :
    (epicInImageComma (E := E) I).IsLeftAdjoint := by
  let L := epicInImageComma (E := E) I
  let t (X : ImageComma (E := E) I) : CostructuredArrow L X :=
    CostructuredArrow.mk (pullbackCounit hE I X)
  have ht (X : ImageComma (E := E) I) : IsTerminal (t X) :=
    IsTerminal.ofUniqueHom
      (fun f => CostructuredArrow.homMk
        (pullbackCounit_fac hE I X f.left f.hom).choose
        (pullbackCounit_fac hE I X f.left f.hom).choose_spec)
      (fun f g => CostructuredArrow.hom_ext _ _
        (pullbackCounit_cancel hE I X f.left (by
          change L.map g.left ≫ (t X).hom = L.map _ ≫ (t X).hom
          rw [CostructuredArrow.w, CostructuredArrow.w])))
  let (X : ImageComma (E := E) I) : HasTerminal (CostructuredArrow L X) :=
    Limits.IsTerminal.hasTerminal (ht X)
  exact isLeftAdjoint_of_costructuredArrowTerminals L

end Images

section PathFiber

open scoped unitInterval _root_.Topology
open TopologyModelSpec (HomotopyFiber fiberProjection)

-- At full contraction the old path occupies the middle third. The outer thirds
-- run along the contraction of its endpoints.
private def middleTime (t s : I) : I :=
  Set.projIcc 0 1 zero_le_one ((1 + 2 * (t : ℝ)) * (s : ℝ) - t)

private def contractionTime (t s : I) : I :=
  t * Set.projIcc 0 1 zero_le_one
    (min ((1 + 2 * (t : ℝ)) * (s : ℝ)) ((1 + 2 * (t : ℝ)) * (1 - (s : ℝ))))

@[simp] private theorem middleTime_start (t : I) : middleTime t 0 = 0 := by
  apply Set.projIcc_of_le_left
  simp [unitInterval.nonneg]

@[simp] private theorem middleTime_end (t : I) : middleTime t 1 = 1 := by
  apply Set.projIcc_of_right_le
  simp only [Set.Icc.coe_one, mul_one]
  linarith [unitInterval.nonneg t]

@[simp] private theorem middleTime_zero (s : I) : middleTime 0 s = s := by
  unfold middleTime
  simp only [Set.Icc.coe_zero, mul_zero, add_zero, one_mul, sub_zero]
  exact Set.projIcc_of_mem _ s.property

@[simp] private theorem contractionTime_start (t : I) : contractionTime t 0 = 0 := by
  have h : Set.projIcc 0 1 zero_le_one
      (min 0 ((1 + 2 * (t : ℝ)) * (1 - 0))) = 0 := by
    exact Set.projIcc_of_le_left _ (min_le_left _ _)
  simp only [contractionTime, Set.Icc.coe_zero, h, mul_zero]

@[simp] private theorem contractionTime_end (t : I) : contractionTime t 1 = 0 := by
  have h : Set.projIcc 0 1 zero_le_one
      (min ((1 + 2 * (t : ℝ)) * (1 : ℝ)) ((1 + 2 * (t : ℝ)) * (1 - 1))) = 0 := by
    apply Set.projIcc_of_le_left
    exact (min_le_right _ _).trans_eq (by simp)
  simp only [contractionTime, Set.Icc.coe_one, h, mul_zero]

@[simp] private theorem contractionTime_zero (s : I) : contractionTime 0 s = 0 :=
  zero_mul _

private theorem contractionTime_one_cases (s : I) :
    middleTime 1 s = 0 ∨ middleTime 1 s = 1 ∨ contractionTime 1 s = 1 := by
  rcases le_or_gt (s : ℝ) (1 / 3) with h | h
  · left
    apply Set.projIcc_of_le_left
    simp only [Set.Icc.coe_one]
    linarith
  rcases le_or_gt (2 / 3) (s : ℝ) with h' | h'
  · right
    left
    apply Set.projIcc_of_right_le
    simp only [Set.Icc.coe_one]
    linarith
  right
  right
  unfold contractionTime
  rw [one_mul]
  apply Set.projIcc_of_right_le
  simp only [Set.Icc.coe_one, le_min_iff]
  constructor <;> linarith

/-- A contraction of the target makes the path fiber project by a homotopy equivalence. -/
private theorem weak_fiberProjection {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (y : Y) (H : (ContinuousMap.id Y).Homotopy (ContinuousMap.const Y y)) :
    IsWeakEquivalence (fiberProjection f y) := by
  let Z := HomotopyFiber f y
  let base : C(X, C(I, Y)) :=
    (show C(X × I, Y) from
      ⟨fun z => H (z.2, f z.1), H.continuous.comp (continuous_snd.prodMk
        (f.continuous.comp continuous_fst))⟩).curry
  have b0 (x : X) : base x 0 = f x := H.apply_zero _
  have b1 (x : X) : base x 1 = y := H.apply_one _
  let adjust : C(I × C(I, Y), C(I, Y)) :=
    (show C((I × C(I, Y)) × I, Y) from
      ⟨fun z => H (contractionTime z.1.1 z.2, z.1.2 (middleTime z.1.1 z.2)), by
        have ha : Continuous (fun z : (I × C(I, Y)) × I => middleTime z.1.1 z.2) := by
          exact continuous_projIcc.comp (by fun_prop)
        have hb : Continuous (fun z : (I × C(I, Y)) × I => contractionTime z.1.1 z.2) := by
          apply Continuous.subtype_mk
          change Continuous (fun z : (I × C(I, Y)) × I => (z.1.1 : ℝ) *
            (Set.projIcc 0 1 zero_le_one
              (min ((1 + 2 * (z.1.1 : ℝ)) * (z.2 : ℝ))
                ((1 + 2 * (z.1.1 : ℝ)) * (1 - (z.2 : ℝ)))) : ℝ))
          exact (continuous_subtype_val.comp continuous_fst.fst).mul
            (continuous_subtype_val.comp (continuous_projIcc.comp (by fun_prop)))
        exact H.continuous.comp (hb.prodMk (continuous_fst.snd.eval ha))⟩).curry
  have adj (t s : I) (q : C(I, Y)) :
      adjust (t, q) s = H (contractionTime t s, q (middleTime t s)) := rfl
  have h0 (t : I) (q : C(I, Y)) : adjust (t, q) 0 = q 0 := by simp [adj]
  have h1 (t : I) (q : C(I, Y)) : adjust (t, q) 1 = q 1 := by simp [adj]
  let j : C(X, Z) :=
    ⟨fun x => ⟨(x, adjust (1, base x)), (h0 _ _).trans (b0 x), (h1 _ _).trans (b1 x)⟩,
      (continuous_id.prodMk (adjust.continuous.comp
        (continuous_const.prodMk base.continuous))).subtype_mk _⟩
  apply weak_of_retraction (s := j) (by ext x; rfl)
  refine ⟨ContinuousMap.Homotopy.symm ?_⟩
  refine
    { toFun := fun z => ⟨(z.2.val.1, adjust (z.1, z.2.val.2)),
        (h0 _ _).trans z.2.property.1, (h1 _ _).trans z.2.property.2⟩
      continuous_toFun :=
        ((continuous_subtype_val.comp continuous_snd).fst.prodMk
          (adjust.continuous.comp (continuous_fst.prodMk
            (continuous_subtype_val.comp continuous_snd).snd))).subtype_mk _
      map_zero_left := ?_
      map_one_left := ?_ }
  · intro p
    apply Subtype.ext
    change (p.val.1, adjust (0, p.val.2)) = p.val
    refine Prod.ext ?_ ?_
    · rfl
    ext t
    simp [adj]
  · intro p
    apply Subtype.ext
    change (p.val.1, adjust (1, p.val.2)) = (p.val.1, adjust (1, base p.val.1))
    refine Prod.ext ?_ ?_
    · rfl
    ext t
    change adjust (1, p.val.2) t = adjust (1, base p.val.1) t
    rw [adj, adj]
    rcases contractionTime_one_cases t with h | h | h
    · rw [h, p.property.1, b0]
    · rw [h, p.property.2, b1]
    · simp [h]

end PathFiber

section Comparisons

open TopologyModelSpec (fiberProjection classifyingVertex)
open KTheoryFoundations.Topology (classifyingNatTrans classifyingTerminalContraction)

private theorem classifying_weak_of_comp_right {C D T : Type u}
    [SmallCategory C] [SmallCategory D] [SmallCategory T] {F : C ⥤ D} {G : D ⥤ T}
    (hG : IsWeakEquivalence (classifyingMap G))
    (h : IsWeakEquivalence (classifyingMap (F ⋙ G))) :
    IsWeakEquivalence (classifyingMap F) := by
  rw [classifyingMap_comp] at h
  exact (whiteheadCompatibility _).2
    (weakHomotopyEquivalence_of_comp _ _ ((whiteheadCompatibility _).1 hG)
      ((whiteheadCompatibility _).1 h))

private theorem classifying_weak_of_comp_left {C D T : Type u}
    [SmallCategory C] [SmallCategory D] [SmallCategory T] {F : C ⥤ D} {G : D ⥤ T}
    (hF : IsWeakEquivalence (classifyingMap F))
    (h : IsWeakEquivalence (classifyingMap (F ⋙ G))) :
    IsWeakEquivalence (classifyingMap G) := by
  apply weak_cancel_left (f := nerveMap F) (g := nerveMap G) hF
  exact h

private theorem classifying_weak_of_leftAdjoint {C D : Type u}
    [SmallCategory C] [SmallCategory D] (L : C ⥤ D) [L.IsLeftAdjoint] :
    IsWeakEquivalence (classifyingMap L) := by
  let R := L.rightAdjoint
  let a := Adjunction.ofIsLeftAdjoint L
  apply weakEquivalence_of_homotopyInverse
  refine ⟨classifyingMap R, ?_, ?_⟩
  · rw [← classifyingMap_comp, ← classifyingMap_id]
    exact (classifyingNatTrans a.unit).symm
  · rw [← classifyingMap_comp, ← classifyingMap_id]
    exact classifyingNatTrans a.counit

variable {A : Type u} [SmallCategory A] [Abelian A]
variable {P : ObjectProperty A} [P.IsSerreClass] {N : A}
variable {E : ExactStructure A} {B : ExactStructure P.FullSubcategory}

private abbrev commaKernel (hB : IsStandard B) (I : ImagePoset P N) :=
  StructuredArrow.proj I (imageFunctor P N E) ⋙ kernelFunctor P N E hB

private theorem commaKernel_weak (hE : IsStandard E) (hB : IsStandard B)
    (I : ImagePoset P N) : IsWeakEquivalence (classifyingMap (commaKernel (E := E) hB I)) := by
  let j := epicInImageComma (E := E) I
  have : j.IsLeftAdjoint := epicInImageCommaAdjoint hE I
  apply classifying_weak_of_comp_left (F := j) (classifying_weak_of_leftAdjoint j)
  let α := Functor.whiskerLeft (epic P I.val E).ι (kernelInclusionNat hB I.val.arrow I.property)
  apply weak_of_homotopic (classifyingNatTrans α)
  exact SerreEpicKernelComparison.epicKernelComparison P I.val E B hE hB
    (kernelFunctor P I.val E hB) (SerreEpicKernelComparison.kernelFunctor_action P I.val E hB)

private theorem imageComma_transport (hE : IsStandard E) (hB : IsStandard B)
    {I J : ImagePoset P N} (f : I ⟶ J) :
    IsWeakEquivalence (classifyingMap (StructuredArrow.map (T := imageFunctor P N E) f)) :=
  classifying_weak_of_comp_right (G := commaKernel hB I) (commaKernel_weak hE hB I)
    (commaKernel_weak hE hB J)

private theorem markingImage_eq_top (X : Over P N E) [Epi X.hom] :
    (markingImage X).val = ⊤ := by
  let m := (imageSubobject X.hom).arrow
  have : Epi m := epi_of_epi_fac (imageSubobject_arrow_comp X.hom)
  exact (Subobject.isIso_arrow_iff_eq_top _).mp (isIso_of_mono_of_epi m)

private theorem epi_of_top_le {X : Over P N E} (h : topImage P N ≤ markingImage X) :
    Epi X.hom := by
  have ht : imageSubobject X.hom = ⊤ := top_unique h
  have : IsIso (imageSubobject X.hom).arrow := (Subobject.isIso_arrow_iff_eq_top _).mpr ht
  rw [← imageSubobject_arrow_comp X.hom]
  infer_instance

private def epicFromTopComma (P : ObjectProperty A) [P.IsSerreClass] (N : A) (E : ExactStructure A) :
    ImageComma (E := E) (topImage P N) ⥤ EpicOver P N E where
  obj x := ⟨x.right, epi_of_top_le (leOfHom x.hom)⟩
  map f := ObjectProperty.homMk f.right

private def epicToTopComma (P : ObjectProperty A) [P.IsSerreClass] (N : A) (E : ExactStructure A) :
    EpicOver P N E ⥤ ImageComma (E := E) (topImage P N) where
  obj x := StructuredArrow.mk (homOfLE (show topImage P N ≤ markingImage x.obj by
    have : Epi x.obj.hom := x.property
    change ⊤ ≤ (markingImage x.obj).val
    rw [markingImage_eq_top x.obj]))
  map f := StructuredArrow.homMk f.hom (Subsingleton.elim _ _)
  map_id _ := StructuredArrow.hom_ext _ _ rfl
  map_comp _ _ := StructuredArrow.hom_ext _ _ rfl

private theorem epicFromTopComma_weak (P : ObjectProperty A) [P.IsSerreClass] (N : A)
    (E : ExactStructure A) : IsWeakEquivalence (classifyingMap (epicFromTopComma P N E)) := by
  let r := epicFromTopComma P N E
  let s := epicToTopComma P N E
  let a : r ⋙ s ⟶ 𝟭 _ :=
    { app := fun _ => StructuredArrow.homMk (𝟙 _) (Subsingleton.elim _ _)
      naturality := by
        intro X Y f
        apply StructuredArrow.hom_ext
        change f.right ≫ 𝟙 _ = 𝟙 _ ≫ f.right
        simp }
  exact weakClassifyingRetraction r s rfl (classifyingNatTrans a)

/-- The inclusion of epic markings is a weak equivalence, conditional on Quillen B. -/
theorem epicInclusion_conditional (quillenB : QuillenBSpec.quillenB.{u}) :
    Specs.D04AllKernel.EpicInclusion.{u} := by
  intro A _ _ P _ N E hE
  let B := ExactStructure.abelianExactStructure P.FullSubcategory
  have hB : IsStandard B := fun _ => Iff.rfl
  let F := imageFunctor P N E
  let i := topImage P N
  have hi : IsTerminal i := IsTerminal.ofUniqueHom (fun j => homOfLE (show j.val ≤ ⊤ from le_top))
    (fun _ _ => Subsingleton.elim _ _)
  obtain ⟨c, hc, hp, _⟩ := quillenB F (imageComma_transport hE hB) i
  obtain ⟨H⟩ := classifyingTerminalContraction hi
  let p := fiberProjection (classifyingMap F) (classifyingVertex i)
  have hw : IsWeakEquivalence p := weak_fiberProjection _ _ H
  have hproj : IsWeakEquivalence (classifyingMap (StructuredArrow.proj i F)) := by
    have h : p.comp c = classifyingMap (StructuredArrow.proj i F) := ContinuousMap.ext hp
    rw [← h]
    exact (whiteheadCompatibility _).2
      (weakHomotopyEquivalence_comp c p ((whiteheadCompatibility _).1 hc)
        ((whiteheadCompatibility _).1 hw))
  exact classifying_weak_of_comp_left
    (F := epicFromTopComma P N E) (G := (epic P N E).ι)
    (epicFromTopComma_weak P N E) hproj

/-- The kernel comparison on all markings, conditional on Quillen B. -/
theorem kernelComparison_conditional (quillenB : QuillenBSpec.quillenB.{u}) :
    Specs.D04AllKernel.KernelComparison.{u} := by
  intro A _ _ P _ N E B hE hB F hF
  exact classifying_weak_of_comp_left (F := (epic P N E).ι)
    (epicInclusion_conditional quillenB P N E hE)
    (SerreEpicKernelComparison.epicKernelComparison P N E B hE hB F hF)

/-- Postcomposition by an arrow inverted in the quotient, conditional on Quillen B. -/
theorem postcomposition_conditional (quillenB : QuillenBSpec.quillenB.{u}) :
    Specs.D04AllKernel.Postcomposition.{u} := by
  intro A _ _ P _ N N' E hE g hg
  let B := ExactStructure.abelianExactStructure P.FullSubcategory
  have hB : IsStandard B := fun _ => Iff.rfl
  have hl := kernelComparison_conditional quillenB P N E B hE hB
    (kernelFunctor P N E hB) (SerreEpicKernelComparison.kernelFunctor_action P N E hB)
  have hr := kernelComparison_conditional quillenB P N' E B hE hB
    (kernelFunctor P N' E hB) (SerreEpicKernelComparison.kernelFunctor_action P N' E hB)
  exact classifying_weak_of_comp_right (G := kernelFunctor P N' E hB) hr
    (weak_of_homotopic (classifyingNatTrans (kernelInclusionNat hB g hg)) hl)

end Comparisons

end KTheoryFoundations.SerreKernelComparison

universe v8_closure_761534c2bfd40b98_u0
theorem _root_.«KTheoryFoundations».«SerreKernelComparison».«epicInclusion» : _root_.«KTheoryFoundations».«Specs».«D04AllKernel».«EpicInclusion».{v8_closure_761534c2bfd40b98_u0} :=
  @_root_.«KTheoryFoundations».«SerreKernelComparison».«epicInclusion_conditional».{v8_closure_761534c2bfd40b98_u0} (@_root_.«KTheoryFoundations».«QuillenB».«quillenB».{v8_closure_761534c2bfd40b98_u0})
theorem _root_.«KTheoryFoundations».«SerreKernelComparison».«kernelComparison» : _root_.«KTheoryFoundations».«Specs».«D04AllKernel».«KernelComparison».{v8_closure_761534c2bfd40b98_u0} :=
  @_root_.«KTheoryFoundations».«SerreKernelComparison».«kernelComparison_conditional».{v8_closure_761534c2bfd40b98_u0} (@_root_.«KTheoryFoundations».«QuillenB».«quillenB».{v8_closure_761534c2bfd40b98_u0})
theorem _root_.«KTheoryFoundations».«SerreKernelComparison».«postcomposition» : _root_.«KTheoryFoundations».«Specs».«D04AllKernel».«Postcomposition».{v8_closure_761534c2bfd40b98_u0} :=
  @_root_.«KTheoryFoundations».«SerreKernelComparison».«postcomposition_conditional».{v8_closure_761534c2bfd40b98_u0} (@_root_.«KTheoryFoundations».«QuillenB».«quillenB».{v8_closure_761534c2bfd40b98_u0})
