import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.RegularEmbeddingSchemeCechClass
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.RegularEmbeddingSchemeScalarTransport
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.RegularEmbeddingSchemeCechResolutionClass
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FiniteLocallyFreeDualTensor
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RegularEmbeddingSchemeCechResolutionClass
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RegularEmbeddingSchemeScalarTransport
noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Functor CategoryTheory.Limits Opposite
open scoped AlgebraicGeometry

universe u

namespace SchemeFoundations.RegularEmbeddingSchemeCechClass

open Specs.SchemeFoundations.RegularEmbeddingSchemeCechClass
open Specs.SchemeFoundations.DerivedSheafHom
open Specs.SchemeFoundations.RegularEmbeddingDualizingSheaf
open SchemeFoundations.LineBundleSpecs
open SchemeFoundations.FiniteLocallyFreeDualTensorSpecs
open SchemeFoundations.FiniteLocallyFreeDualTensor (mapInternalHom_section dualTensorHom
  dualTensorHom_isComparison dualTensorHom_natural)
open private homPresheafIso from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles

attribute [local instance] HasDerivedCategory.standard
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

private theorem homToSheaf_surjective {X : Scheme.{u}} (E W : X.Modules) (U : X.Opens) :
    Function.Surjective ((homToSheaf E W).app (op U)) :=
  fun x ↦ ⟨(homPresheafIso E W).inv.app (op U) x,
    congr($((homPresheafIso E W).inv_hom_id).app (op U) x)⟩

private theorem internalMap_eq (H : InternalMaps.{u}) {X : Scheme.{u}}
    {E E' W W' : X.Modules} (f : E' ⟶ E) (g : W ⟶ W') :
    H.map f g = mapInternalHom f g := by
  ext U x
  obtain ⟨a, rfl⟩ := homToSheaf_surjective E W U x
  obtain ⟨b, hb, hb₁⟩ := H.app f g U a
  rw [hb, mapInternalHom_section]
  congr 1
  exact localHom_ext hb₁

private theorem dualTensor_unique {X : Scheme.{u}} {E W : X.Modules}
    {η θ : tensor (dual E) W ⟶ internalHom E W}
    (hη : IsDualTensorComparison E W η) (hθ : IsDualTensorComparison E W θ) : η = θ := by
  apply SchemeFoundations.LineBundles.tensor_hom_ext
  intro U a w
  obtain ⟨f, rfl⟩ := homToSheaf_surjective E (unit X) U a
  obtain ⟨g, hg, hg₁⟩ := hη U f w
  obtain ⟨g', hg', hg'₁⟩ := hθ U f w
  rw [hg, hg', localHom_ext (fun V s ↦ (hg₁ V s).trans (hg'₁ V s).symm)]

variable {Z P : Scheme.{u}} {i : Z ⟶ P} {A : ClosedAdjunction i}
variable {H : InternalMaps.{u}} {F : ClosedHom A H}
variable {S : SignedModel H} {D : DerivedModel H S} {C : SectionsComparison D}
variable {I : InjectiveComplex P} {L : InjectiveAdjunction A I} {G : HomAdjunction F C L}

open Specs.SchemeFoundations.CechEvaluationComposition (CohomologyComparison EvaluationPairing)
open Specs.SchemeFoundations.OrderedCechRoofComparison
  (LocalCoefficients IsInternalHomCoefficients IsCanonicalComparison)

private theorem evaluationPairing_comparison {R : CommRingCat.{u}} {X : Scheme.{u}}
    (q : X ⟶ Spec R) {J : Type u} [LinearOrder J] {U : J → X.Opens}
    {e : CohomologyComparison q U} {E W : X.Modules} {hW : W.IsQuasicoherent}
    (T : EvaluationPairing q U e E W hW) :
    IsDualTensorComparison E W T.dualTensor.hom := by
  intro V a w
  let t := tensorSection (dual E) W V ((homToSheaf E (unit X)).app (op V) a) w
  let v := T.dualTensor.hom.app V t
  let b := T.localHom.toLocal V v
  refine ⟨b, ?_, ?_⟩
  · obtain ⟨v', hv'⟩ := homToSheaf_surjective E W V v
    change v = (homToSheaf E W).app (op V) (T.localHom.toLocal V v)
    rw [← hv', T.localHom_eq V v']
  · intro V' s
    let j := V'.hom
    have hrestrict : b.restrict j =
        T.localHom.toLocal V'.left (T.dualTensor.hom.app V'.left
          (tensorSection (dual E) W V'.left
            ((homToSheaf E (unit X)).app (op V'.left) (a.restrict j))
            (W.presheaf.map j.op w))) := by
      rw [← T.localHom.naturality j v]
      congr 1
      change (internalHom E W).val.map j.op (T.dualTensor.hom.app V t) = _
      have h : (internalHom E W).val.map j.op (T.dualTensor.hom.app V t) =
          T.dualTensor.hom.app V'.left (restrictSection j t) :=
        (PresheafOfModules.naturality_apply T.dualTensor.hom.val j.op t).symm
      rw [h]
      congr 1
      change restrictSection j t = _
      have ht := SchemeFoundations.LineBundles.restrictSection_tensorSection (M := dual E)
        (N := W) j ((homToSheaf E (unit X)).app (op V) a) w
      refine ht.trans ?_
      exact congrArg (fun z ↦ tensorSection (dual E) W V'.left z (W.presheaf.map j.op w))
        (PresheafOfModules.naturality_apply (homToSheaf E (unit X)) j.op a).symm
    have hv := T.dualTensor_eq V'.left (a.restrict j) (W.presheaf.map j.op w) s
    change (b.restrict j).val.apply (Over.mk (𝟙 V'.left)) s =
      (show Γ(X, V'.left) from (a.restrict j).val.apply (Over.mk (𝟙 V'.left)) s) •
        W.presheaf.map j.op w
    rw [hrestrict]
    exact hv

/-- The identification in the regular comparison equals the one used by the
ordered Čech pairing, by the common local evaluation formula. -/
private theorem dualTensor_eq_evaluationPairing {R : CommRingCat.{u}} {X : Scheme.{u}}
    {H : InternalMaps.{u}} (q : X ⟶ Spec R) {J : Type u} [LinearOrder J] {U : J → X.Opens}
    {e : CohomologyComparison q U} {E W : X.Modules} {hW : W.IsQuasicoherent}
    (O : DualTensor H E) (T : EvaluationPairing q U e E W hW) :
    O.iso W = T.dualTensor :=
  Iso.ext (dualTensor_unique (O.evaluates W) (evaluationPairing_comparison q T))

/-- The section comparison sends the class of a chain map to its localization. -/
private theorem comparison_onChainMap {X : Scheme.{u}} (C : SectionsComparison D) (U : X.Opens)
    (B : BoundedComplex X) (J : InjectiveComplex X) (r : ℤ) (f : B.obj ⟶ J.obj⟦r⟧) :
    let Q := DerivedCategory.Q (C := X.Modules)
    let R := onOpenComplex U
    let K := R.obj B.obj
    let L := R.obj J.obj
    let z := CochainComplex.HomComplex.Cocycle.equivHomShift
      (R.map f ≫ (R.commShiftIso r).hom.app J.obj)
    let x := (modelAbelianHomology S U B.obj J.obj r).inv
      ((CochainComplex.HomComplex.homologyAddEquiv K L r).symm (CochainComplex.HomComplex.CohomologyClass.mk z))
    C.comparison U ((boundedQ X).obj B) ((injectiveQ X).obj J) r
        (modelSectionMap D U B J r x) =
      restrictMorph U r (Q.map f ≫ (Q.commShiftIso r).hom.app J.obj ≫
        (shiftFunctor _ r).map (injectiveQIso J).inv) := by
  let Q := DerivedCategory.Q (C := X.Modules)
  let Q' := DerivedCategory.Q (C := U.toScheme.Modules)
  let R := onOpenComplex U
  let R' := onOpenDerived U
  let e := (onOpen U).mapDerivedCategoryFactors
  let f₀ : ShiftedHom B.obj J.obj r := f
  let z := CochainComplex.HomComplex.Cocycle.equivHomShift (f₀.map R)
  let x := (modelAbelianHomology S U B.obj J.obj r).inv
      ((CochainComplex.HomComplex.homologyAddEquiv (R.obj B.obj) (R.obj J.obj) r).symm
        (CochainComplex.HomComplex.CohomologyClass.mk z))
  change C.comparison U ((boundedQ X).obj B) ((injectiveQ X).obj J) r
      (modelSectionMap D U B J r x) = _
  refine (C.onCocycle U B J r z).trans ?_
  have he := ShiftedHom.map_naturality_2 f₀ e
  rw [ShiftedHom.comp_mk₀, ShiftedHom.mk₀_comp,
    ShiftedHom.comp_map, ShiftedHom.comp_map] at he
  have he' : (e.hom.app B.obj ≫ ((f₀.map R).map Q') ≫
      (shiftFunctor _ r).map (e.inv.app J.obj)) = ((f₀.map Q).map R') := he
  change e.hom.app B.obj ≫ Q'.map (CochainComplex.HomComplex.Cocycle.equivHomShift.symm z) ≫
    (Q'.commShiftIso r).hom.app (R.obj J.obj) ≫
      (shiftFunctor _ r).map (e.inv.app J.obj ≫ R'.map (injectiveQIso J).inv) = _
  have hz : CochainComplex.HomComplex.Cocycle.equivHomShift.symm z = f₀.map R :=
    CochainComplex.HomComplex.Cocycle.equivHomShift.symm_apply_apply _
  rw [hz]
  simp only [Functor.map_comp]
  have he'' : e.hom.app B.obj ≫ Q'.map (f₀.map R) ≫ (Q'.commShiftIso r).hom.app (R.obj J.obj) ≫
      (shiftFunctor _ r).map (e.inv.app J.obj) = ((f₀.map Q).map R') := by
    simpa only [ShiftedHom.map, Category.assoc] using he'
  rw [reassoc_of% he'']
  unfold restrictMorph
  simp only [ShiftedHom.map, Functor.map_comp, Category.assoc]
  change R'.map (Q.map f₀) ≫ R'.map ((Q.commShiftIso r).hom.app J.obj) ≫ _ =
      R'.map (Q.map f₀) ≫ R'.map ((Q.commShiftIso r).hom.app J.obj) ≫ _
  rw [R'.commShiftIso_hom_naturality (injectiveQIso J).inv r]

open Specs.SchemeFoundations.OrderedCechSource (restrictMap)

open _root_.SchemeFoundations.DerivedSchemeSections (sections baseScalars)
open Specs.SchemeFoundations.DerivedSchemeSections (baseCohomologyValue rightDerivedPostcompose)

open CochainComplex.HomComplex (Triplet)
open AdvancedHomologicalAlgebra.CechToCohomology (natResolutionPlus natResolutionPlusι)

private theorem localHom_eq_restrictMap {X : Scheme.{u}} {M N : X.Modules}
    {U : X.Opens} (f : M ⟶ N) (a : HomOn M N U)
    (h : ∀ (V : U.toScheme.Opens) (x : Γ(M.restrict U.ι, V)),
      ((onOpen U).map f).app V x =
        (N.restrictAppIso U.ι V).inv (a.val.apply
          (Over.mk (homOfLE (U.ι_image_le V))) ((M.restrictAppIso U.ι V).hom x))) :
    a = restrictMap f U := by
  apply localHom_ext
  rintro ⟨W, ⟨⟨⟩⟩, w⟩ s
  have hW : ∃ V : U.toScheme.Opens, U.ι ''ᵁ V = W := by
    refine ⟨U.ι ⁻¹ᵁ W, ?_⟩
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
    exact inf_eq_right.mpr (leOfHom w)
  obtain ⟨V, rfl⟩ := hW
  have hV := h V ((M.restrictAppIso U.ι V).inv s)
  have hj : w = homOfLE (U.ι_image_le V) := Subsingleton.elim _ _
  subst w
  exact hV.symm

/-- The ordinary cocycle of a shifted chain map has the corresponding section
of internal Hom in each signed-model projection. -/
private theorem sectionProjection_onChainMap {X : Scheme.{u}} (S : SignedModel H) (U : X.Opens)
    {B J : Complex X} (r : ℤ) (f : B ⟶ J⟦r⟧) (t : Triplet r) :
    let R := onOpenComplex U
    let z := CochainComplex.HomComplex.Cocycle.equivHomShift
      (R.map f ≫ (R.commShiftIso r).hom.app J)
    let x := (S.sectionIso U B J).inv.f r z.val
    let a := f.f t.p ≫ (J.shiftFunctorObjXIso r t.p t.q t.hpq.symm).hom
    ((S.degreeIso B J r).hom ≫ Pi.π _ t).app U x =
      (homToSheaf _ _).app (op U) (restrictMap a U) := by
  let R := onOpenComplex U
  let z := CochainComplex.HomComplex.Cocycle.equivHomShift
      (R.map f ≫ (R.commShiftIso r).hom.app J)
  let x := (S.sectionIso U B J).inv.f r z.val
  let a := f.f t.p ≫ (J.shiftFunctorObjXIso r t.p t.q t.hpq.symm).hom
  have hz : (S.sectionIso U B J).hom.f r x = z.val := by
    dsimp only [x]
    rw [← ConcreteCategory.comp_apply, ← HomologicalComplex.comp_f,
      Iso.inv_hom_id, HomologicalComplex.id_f]
    rfl
  have hcomp : z.val.v t.p t.q t.hpq = (onOpen U).map a := by
    obtain ⟨m, q, hq⟩ := t
    subst q
    dsimp only [z, a]
    simp only [CochainComplex.HomComplex.Cocycle.equivHomShift_apply,
      CochainComplex.HomComplex.Cocycle.rightUnshift,
      CochainComplex.HomComplex.Cocycle.ofHom,
      CochainComplex.HomComplex.Cocycle.mk_coe,
      CochainComplex.HomComplex.Cochain.rightUnshift_v _ _ _ _ _ _ _ (add_zero m),
      CochainComplex.HomComplex.Cochain.ofHom_v, HomologicalComplex.comp_f,
      CochainComplex.shiftFunctorObjXIso, HomologicalComplex.XIsoOfEq_rfl,
      Iso.refl_hom, Functor.map_comp]
    change ((onOpen U).map (f.f m) ≫ 𝟙 _) ≫ 𝟙 _ =
      (onOpen U).map (f.f m) ≫ (onOpen U).map (𝟙 _)
    rw [(onOpen U).map_id, Category.comp_id, Category.comp_id]
  obtain ⟨y, hy, h⟩ := S.section_component U B J r t x
  change ((S.degreeIso B J r).hom ≫ Pi.π _ t).app U x = _
  rw [hy]
  apply congrArg ((homToSheaf _ _).app (op U))
  apply localHom_eq_restrictMap a y
  intro V s
  have hv := h V s
  rw [hz, hcomp] at hv
  exact hv

open CochainComplex.HomComplex (Cocycle CohomologyClass)

/-- A morphism between the shifted models is represented by an actual chain
map when the target model is bounded below and termwise injective. -/
private theorem liftShiftedChainMap {X : Scheme.{u}} (J : Complex X) (I : InjectiveComplex X)
    (n d : ℤ) (f : (DerivedCategory.Q.obj J)⟦n⟧ ⟶ (DerivedCategory.Q.obj I.obj)⟦d⟧) :
    ∃ φ : J⟦n⟧ ⟶ I.obj⟦d⟧,
      (DerivedCategory.Q.commShiftIso n).inv.app J ≫ DerivedCategory.Q.map φ ≫
        (DerivedCategory.Q.commShiftIso d).hom.app I.obj = f := by
  let Q := DerivedCategory.Q (C := X.Modules)
  obtain ⟨b, hb⟩ := I.property.1
  letI : I.obj.IsStrictlyGE b := hb
  letI (r : ℤ) : Injective (I.obj.X r) := I.property.2 r
  letI := CochainComplex.isKInjective_of_injective I.obj b
  let τ := Q.commShiftIso n
  let f' : ShiftedHom (Q.obj (J⟦n⟧)) (Q.obj I.obj) d := τ.hom.app J ≫ f
  letI : Localization.HasSmallLocalizedShiftedHom.{u + 1}
      (HomologicalComplex.quasiIso X.Modules (.up ℤ)) ℤ (J⟦n⟧) I.obj :=
    fun _ _ ↦ Localization.hasSmallLocalizedHom_of_isLocalization _ Q
  let e := (CohomologyClass.equivOfIsKInjective (K := J⟦n⟧) (L := I.obj) (n := d)).trans
    (Localization.SmallShiftedHom.equiv (HomologicalComplex.quasiIso X.Modules (.up ℤ)) Q)
  obtain ⟨x, hx⟩ := e.surjective f'
  obtain ⟨z, rfl⟩ := x.mk_surjective
  refine ⟨Cocycle.equivHomShift.symm z, ?_⟩
  have hz : Q.map (Cocycle.equivHomShift.symm z) ≫ (Q.commShiftIso d).hom.app I.obj = f' := by
    exact (CohomologyClass.equiv_toSmallShiftedHom_mk z).symm.trans hx
  change τ.inv.app J ≫ Q.map (Cocycle.equivHomShift.symm z) ≫ _ = _
  rw [hz]
  exact Iso.inv_hom_id_app_assoc τ J f

/-- Applying an exact functor to a morphism of shifted derived models agrees
with applying it termwise to a chain representative. -/
private theorem exactFunctor_shiftedChainMap {V W : Type*} [Category* V] [Abelian V]
    [Category* W] [Abelian W] (T : V ⥤ W) [T.Additive] [PreservesFiniteLimits T]
    [PreservesFiniteColimits T] {J J' : CochainComplex V ℤ} (n d : ℤ)
    (φ : J⟦n⟧ ⟶ J'⟦d⟧) :
    let Q := DerivedCategory.Q (C := V)
    let Q' := DerivedCategory.Q (C := W)
    let E := T.mapDerivedCategoryFactors
    let T₁ := T.mapDerivedCategory
    let T₀ := T.mapHomologicalComplex (.up ℤ)
    let f := (Q.commShiftIso n).inv.app J ≫ Q.map φ ≫ (Q.commShiftIso d).hom.app J'
    (shiftFunctor _ n).map (E.inv.app J) ≫ (T₁.commShiftIso n).inv.app (Q.obj J) ≫
        T₁.map f ≫ (T₁.commShiftIso d).hom.app (Q.obj J') ≫
        (shiftFunctor _ d).map (E.hom.app J') =
      (Q'.commShiftIso n).inv.app (T₀.obj J) ≫ Q'.map
        ((T₀.commShiftIso n).inv.app J ≫ T₀.map φ ≫ (T₀.commShiftIso d).hom.app J') ≫
          (Q'.commShiftIso d).hom.app (T₀.obj J') := by
  let Q := DerivedCategory.Q (C := V)
  let Q' := DerivedCategory.Q (C := W)
  let E := T.mapDerivedCategoryFactors
  let T₁ := T.mapDerivedCategory
  let T₀ := T.mapHomologicalComplex (.up ℤ)
  let h₁ := (Q ⋙ T₁).commShiftIso n
  let h₂ := (T₀ ⋙ Q').commShiftIso n
  have hn' : (shiftFunctor _ n).map (E.inv.app J) ≫ h₁.inv.app J =
        h₂.inv.app J ≫ E.inv.app (J⟦n⟧) := by
    have h := E.inv.app_shift n J
    change E.inv.app (J⟦n⟧) = h₂.hom.app J ≫
      (shiftFunctor _ n).map (E.inv.app J) ≫ h₁.inv.app J at h
    rw [h, Iso.inv_hom_id_app_assoc]
  have hφ := E.hom.naturality φ
  simp only [Functor.comp_map] at hφ
  simp only [Functor.map_comp, Category.assoc]
  have hd' : T₁.map ((Q.commShiftIso d).hom.app J') ≫ (T₁.commShiftIso d).hom.app (Q.obj J') ≫
        (shiftFunctor _ d).map (E.hom.app J') =
      E.hom.app (J'⟦d⟧) ≫ Q'.map ((T₀.commShiftIso d).hom.app J') ≫
        (Q'.commShiftIso d).hom.app (T₀.obj J') := by
    simpa only [Functor.commShiftIso_comp_hom_app, Functor.comp_obj, Category.assoc] using
      E.hom.shift_app_comm d J'
  rw [hd', reassoc_of% hφ]
  have hn'' : (shiftFunctor _ n).map (E.inv.app J) ≫ (T₁.commShiftIso n).inv.app (Q.obj J) ≫
        T₁.map ((Q.commShiftIso n).inv.app J) ≫ E.hom.app (J⟦n⟧) =
      (Q'.commShiftIso n).inv.app (T₀.obj J) ≫ Q'.map ((T₀.commShiftIso n).inv.app J) := by
    have h := (reassoc_of% hn') (E.hom.app (J⟦n⟧))
    simp only [h₁, h₂, Functor.commShiftIso_comp_inv_app, Functor.comp_obj,
      Category.assoc, Iso.inv_hom_id_app] at h
    exact h
  rw [reassoc_of% hn'']

/-- Compose a cochain representative with a map between two shifted models,
then put the target in the total cohomological degree. -/
private def shiftedChainComposite {V : Type*} [Category* V] [Preadditive V]
    {A J J' : CochainComplex V ℤ} {n d r s t : ℤ}
    (hs : n + r = s) (ht : d + r = t) (g : A ⟶ J⟦s⟧) (f : J⟦n⟧ ⟶ J'⟦d⟧) :
    A ⟶ J'⟦t⟧ :=
  g ≫ (shiftFunctorAdd' _ n r s hs).hom.app J ≫
    (shiftFunctor _ r).map f ≫ (shiftFunctorAdd' _ d r t ht).inv.app J'

/-- The same composition after localization, with the two shift identifications
inserted on the map between the models. -/
private theorem map_shiftedChainComposite {V : Type*} [Category* V] [Preadditive V]
    {D : Type*} [Category* D] [HasShift D ℤ]
    (Q : CochainComplex V ℤ ⥤ D) [Q.CommShift ℤ]
    {A J J' : CochainComplex V ℤ} {n d r s t : ℤ}
    (hs : n + r = s) (ht : d + r = t) (g : A ⟶ J⟦s⟧) (f : J⟦n⟧ ⟶ J'⟦d⟧) :
    ShiftedHom.map (shiftedChainComposite hs ht g f) Q =
      ShiftedHom.map g Q ≫ (shiftFunctorAdd' _ n r s hs).hom.app (Q.obj J) ≫
        (shiftFunctor _ r).map ((Q.commShiftIso n).inv.app J ≫ Q.map f ≫
          (Q.commShiftIso d).hom.app J') ≫ (shiftFunctorAdd' _ d r t ht).inv.app (Q.obj J') := by
  have hsQ := congrArg (fun e => e.hom.app J) (Q.commShiftIso_add' hs)
  have htQ := congrArg (fun e => e.hom.app J') (Q.commShiftIso_add' ht)
  simp only [Functor.CommShift.isoAdd'_hom_app] at hsQ htQ
  have h₁ :
      Q.map ((shiftFunctorAdd' _ n r s hs).hom.app J) ≫
        (Q.commShiftIso r).hom.app (J⟦n⟧) =
      (Q.commShiftIso s).hom.app J ≫ (shiftFunctorAdd' _ n r s hs).hom.app (Q.obj J) ≫
        (shiftFunctor _ r).map ((Q.commShiftIso n).inv.app J) := by
    rw [hsQ]
    simp only [Category.assoc, Iso.inv_hom_id_app_assoc, ← Functor.map_comp,
      Iso.hom_inv_id_app]
    erw [(shiftFunctor D r).map_id, Category.comp_id]
  have h₂ :
      Q.map ((shiftFunctorAdd' _ d r t ht).inv.app J') ≫ (Q.commShiftIso t).hom.app J' =
      (Q.commShiftIso r).hom.app (J'⟦d⟧) ≫
        (shiftFunctor _ r).map ((Q.commShiftIso d).hom.app J') ≫
          (shiftFunctorAdd' _ d r t ht).inv.app (Q.obj J') := by
    rw [htQ, ← Functor.map_comp_assoc, Iso.inv_hom_id_app, Q.map_id, Category.id_comp]
  simp only [ShiftedHom.map, shiftedChainComposite, Functor.map_comp, Category.assoc]
  rw [h₂, reassoc_of% (Q.commShiftIso_hom_naturality f r), reassoc_of% h₁]

set_option backward.isDefEq.respectTransparency false in
/-- The component of the shifted composite is given by the corresponding two
components of the original representatives. -/
private theorem shiftedChainComposite_f {V : Type*} [Category* V] [Preadditive V]
    {A J J' : CochainComplex V ℤ} {n d r s t : ℤ}
    (hs : n + r = s) (ht : d + r = t) (g : A ⟶ J⟦s⟧) (f : J⟦n⟧ ⟶ J'⟦d⟧) :
    (shiftedChainComposite hs ht g f).f 0 ≫
        (J'.shiftFunctorObjXIso t 0 t (zero_add t).symm).hom =
      g.f 0 ≫ (J.shiftFunctorObjXIso s 0 s (zero_add s).symm).hom ≫
        (J.shiftFunctorObjXIso n r s (by omega)).inv ≫ f.f r ≫
        (J'.shiftFunctorObjXIso d r t (by omega)).hom := by
  have hh := (HomologicalComplex.XIsoOfEq_hom_naturality f (zero_add r)).symm
  change ((J⟦n⟧).XIsoOfEq (zero_add r)).hom ≫ f.f r =
    f.f (0 + r) ≫ ((J'⟦d⟧).XIsoOfEq (zero_add r)).hom at hh
  simp only [HomologicalComplex.XIsoOfEq, eqToIso] at hh
  simp only [shiftedChainComposite, HomologicalComplex.comp_f,
    CochainComplex.shiftFunctorAdd'_hom_app_f', CochainComplex.shiftFunctorAdd'_inv_app_f',
    CochainComplex.shiftFunctor_map_f', CochainComplex.shiftFunctorObjXIso,
    HomologicalComplex.XIsoOfEq, eqToIso, Category.assoc, eqToHom_trans]
  have he : f.f (0 + r) ≫ eqToHom (congrArg J'.X (by omega :
        (0 + r) + d = t)) =
      eqToHom (congrArg J.X (by omega : (0 + r) + n = r + n)) ≫
        f.f r ≫ eqToHom (congrArg J'.X (by omega : r + d = t)) := by
    conv_lhs =>
      rw [show (eqToHom (congrArg J'.X (by omega : (0 + r) + d = t))) =
        eqToHom (congrArg J'.X (by omega : (0 + r) + d = r + d)) ≫
          eqToHom (congrArg J'.X (by omega : r + d = t)) from (eqToHom_trans _ _).symm]
    rw [← Category.assoc, ← hh, Category.assoc]
  rw [he]
  simp only [eqToHom_trans_assoc]

/-- The exact coefficient functor in the dualizing comparison has the same
internal-Hom morphisms as the coefficient functor in the Čech comparison. -/
private def dualTensorToInternalHom {H : InternalMaps.{u}} {X : Scheme.{u}}
    {E : X.Modules} (O : DualTensor H E) : O.homFunctor ≅ internalHomFunctor E :=
  NatIso.ofComponents O.objIso (fun f => by
    erw [O.homMap f, internalMap_eq]
    rfl)

private def onTop_fullyFaithful (X : Scheme.{u}) : (onOpen (⊤ : X.Opens)).FullyFaithful := by
  let U : X.Opens := ⊤
  let a := Scheme.Modules.restrictAdjunction U.ι
  letI : IsIso U.ι := inferInstanceAs (IsIso (Scheme.topIso X).hom)
  haveI : IsIso a.unit := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro M
    apply Scheme.Modules.Hom.isIso_iff_isIso_app.mpr
    intro V
    have hv : U.ι ''ᵁ (U.ι ⁻¹ᵁ V) = V := by
      rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Hom.opensRange_of_isIso, inf_eq_right.mpr le_top]
    have he : homOfLE (U.ι.image_preimage_le V) = eqToHom hv := Subsingleton.elim _ _
    change IsIso (((Scheme.Modules.restrictAdjunction U.ι).unit.app M).app V)
    rw [Scheme.Modules.restrictAdjunction_unit_app_app, he]
    infer_instance
  exact a.fullyFaithfulLOfIsIsoUnit

private theorem mapCyclesIso_homologyπ {V W : Type*} [Category* V] [Abelian V]
    [Category* W] [Abelian W] (F : V ⥤ W) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] (K : ShortComplex V) :
    (K.mapCyclesIso F).inv ≫ (K.map F).homologyπ =
      F.map K.homologyπ ≫ (K.mapHomologyIso F).inv := by
  apply (cancel_mono (K.mapHomologyIso F).hom).mp
  rw [Category.assoc, AdvancedHomologicalAlgebra.CechToCohomology.homologyπ_mapHomologyIso,
    Iso.inv_hom_id_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

private theorem representative_on_top {X : Scheme.{u}} {H : InternalMaps.{u}} (S : SignedModel H)
    (B : BoundedComplex X) (J : InjectiveComplex X) (s : ℤ)
    (z : ((moduleSections (⊤ : X.Opens)).obj (homModel S B J).obj).cycles s) :
    ∃ g : B.obj ⟶ J.obj⟦s⟧,
      let R := onOpenComplex (⊤ : X.Opens)
      let V := (moduleSections (⊤ : X.Opens)).obj (homModel S B J).obj
      let c := Cocycle.equivHomShift (R.map g ≫ (R.commShiftIso s).hom.app J.obj)
      ((S.sectionIso ⊤ B.obj J.obj).hom.f s) (V.iCycles s z) = c.val ∧
      (modelAbelianHomology S ⊤ B.obj J.obj s).hom (V.homologyπ s z) =
        (CochainComplex.HomComplex.homologyAddEquiv (R.obj B.obj) (R.obj J.obj) s).symm
          (CohomologyClass.mk c) := by
  let V := (moduleSections (⊤ : X.Opens)).obj (homModel S B J).obj
  let R := onOpenComplex (⊤ : X.Opens)
  let F := forget₂ (ModuleCat.{u} Γ(X, (⊤ : X.Opens))) AddCommGrpCat.{u}
  let P := CochainComplex.HomComplex (R.obj B.obj) (R.obj J.obj)
  let η := HomologicalComplex.shortComplexFunctor AddCommGrpCat.{u} (.up ℤ) s
  let a := η.map (S.sectionIso ⊤ B.obj J.obj).hom
  let c₀ := ((V.sc s).mapCyclesIso F).inv z
  let c₁ := ShortComplex.cyclesMap a c₀
  let h := CochainComplex.HomComplex.leftHomologyData (R.obj B.obj) (R.obj J.obj) s
  let c : Cocycle (R.obj B.obj) (R.obj J.obj) s := h.cyclesIso.hom c₁
  letI : (onOpen (⊤ : X.Opens)).Full := (onTop_fullyFaithful X).full
  letI : (onOpen (⊤ : X.Opens)).Faithful := (onTop_fullyFaithful X).faithful
  letI : R.Full := inferInstanceAs ((onOpen (⊤ : X.Opens)).mapHomologicalComplex (.up ℤ)).Full
  let f := Cocycle.equivHomShift.symm c
  let g := R.preimage (f ≫ (R.commShiftIso s).inv.app J.obj)
  have hg : R.map g ≫ (R.commShiftIso s).hom.app J.obj = f := by
    simp [g, Category.assoc]
  refine ⟨g, ?_⟩
  dsimp only
  have hc : Cocycle.equivHomShift (R.map g ≫ (R.commShiftIso s).hom.app J.obj) = c :=
    (congrArg Cocycle.equivHomShift hg).trans (Cocycle.equivHomShift.apply_symm_apply c)
  erw [hc]
  constructor
  · have hi : h.cyclesIso.hom ≫ h.i = (P.sc s).iCycles :=
      h.cyclesIso_hom_comp_i
    have ha := ShortComplex.cyclesMap_i a
    have hf : ((V.sc s).mapCyclesIso F).inv ≫ ((V.sc s).map F).iCycles =
        F.map (V.sc s).iCycles := by
      rw [← ShortComplex.mapCyclesIso_hom_iCycles, Iso.inv_hom_id_assoc]
    calc
      (S.sectionIso ⊤ B.obj J.obj).hom.f s (V.iCycles s z) = (P.sc s).iCycles c₁ := by
        rw [show (P.sc s).iCycles c₁ = a.τ₂ (((V.sc s).map F).iCycles c₀) from congr($ha c₀),
          show ((V.sc s).map F).iCycles c₀ = V.iCycles s z from congr($hf z)]
        rfl
      _ = c.val := (congr($hi c₁)).symm
  · apply (CochainComplex.HomComplex.homologyAddEquiv (R.obj B.obj) (R.obj J.obj) s).injective
    rw [AddEquiv.apply_symm_apply]
    have hf := mapCyclesIso_homologyπ F (V.sc s)
    have ha := ShortComplex.homologyπ_naturality a
    have hi := h.homologyπ_comp_homologyIso_hom
    have h₁ : (F.map (V.sc s).homologyπ ≫ ((V.sc s).mapHomologyIso F).inv) z =
        ((V.sc s).map F).homologyπ c₀ := (congr($hf z)).symm
    have h₂ : ShortComplex.homologyMap a (((V.sc s).map F).homologyπ c₀) =
        (P.sc s).homologyπ c₁ := congr($ha c₀)
    have h₃ : h.homologyIso.hom ((P.sc s).homologyπ c₁) = CohomologyClass.mk c :=
      congr($hi c₁)
    exact congrArg (fun x ↦ h.homologyIso.hom (ShortComplex.homologyMap a x)) h₁ |>.trans
      ((congrArg (fun x ↦ h.homologyIso.hom x) h₂).trans h₃)

open Specs.SchemeFoundations.OrderedCechRoofComparison (mapResolution)
open AdvancedHomologicalAlgebra.CechToCohomology (mapExtendIso mapExtendIso_hom_f)

private def coefficientResolutionIso {X : Scheme.{u}} {H : InternalMaps.{u}}
    {E W : X.Modules} (O : DualTensor H E) (I : InjectiveResolution W)
    [ (internalHomFunctor E).Additive ] [ (internalHomFunctor E).PreservesHomology ]
    [ (internalHomFunctor E).PreservesInjectiveObjects ] :
    letI := O.additive
    (O.homFunctor.mapHomologicalComplex (.up ℤ)).obj I.cochainComplex ≅
      (mapResolution (internalHomFunctor E) I).cochainComplex := by
  letI := O.additive
  exact (NatIso.mapHomologicalComplex (dualTensorToInternalHom O) (.up ℤ)).app I.cochainComplex ≪≫
    mapExtendIso (internalHomFunctor E) I.cocomplex ComplexShape.embeddingUpNat

private theorem coefficientResolutionIso_component {X : Scheme.{u}} {H : InternalMaps.{u}}
    {E W : X.Modules} (O : DualTensor H E) (I : InjectiveResolution W)
    [ (internalHomFunctor E).Additive ] [ (internalHomFunctor E).PreservesHomology ]
    [ (internalHomFunctor E).PreservesInjectiveObjects ] (b : ℕ) :
    let B := mapResolution (internalHomFunctor E) I
    (coefficientResolutionIso O I).hom.f (b : ℤ) ≫ (B.cochainComplexXIso b b rfl).hom =
      (O.objIso (I.cochainComplex.X (b : ℤ))).hom ≫
        (internalHomFunctor E).map (I.cochainComplexXIso b b rfl).hom := by
  letI := O.additive
  dsimp only [coefficientResolutionIso, Iso.trans_hom, HomologicalComplex.comp_f]
  rw [Category.assoc]
  have h := mapExtendIso_hom_f (internalHomFunctor E) I.cocomplex
    ComplexShape.embeddingUpNat (show ComplexShape.embeddingUpNat.f b = (b : ℤ) from rfl)
  erw [h]
  rfl

private theorem mapResolution_ι'_square {V W : Type*} [Category* V] [Abelian V]
    [Category* W] [Abelian W] {F T : V ⥤ W} [F.Additive] [T.Additive]
    (α : F ≅ T) {N : V} (I : InjectiveResolution N) (B : InjectiveResolution (T.obj N))
    (c : (F.mapHomologicalComplex (.up ℤ)).obj I.cochainComplex ⟶ B.cochainComplex)
    (v : T.obj (I.cocomplex.X 0) ⟶ B.cocomplex.X 0)
    (hc : c.f 0 ≫ (B.cochainComplexXIso 0 0 rfl).hom =
      α.hom.app (I.cochainComplex.X 0) ≫ T.map (I.cochainComplexXIso 0 0 rfl).hom ≫ v)
    (hB : B.ι.f 0 = (HomologicalComplex.singleObjXSelf (.up ℕ) 0 (T.obj N)).hom ≫
      T.map ((HomologicalComplex.singleObjXSelf (.up ℕ) 0 N).inv ≫ I.ι.f 0) ≫ v) :
    (F.mapHomologicalComplex (.up ℤ)).map I.ι' ≫ c =
      (HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).hom.app N ≫
        (CochainComplex.singleFunctor W 0).map (α.hom.app N) ≫ B.ι' := by
  let a := (HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).app N
  let s := CochainComplex.singleFunctor W 0
  let a₀ := HomologicalComplex.singleObjXSelf (.up ℤ) 0 N
  let a₁ := HomologicalComplex.singleObjXSelf (.up ℤ) 0 (F.obj N)
  let a₂ := HomologicalComplex.singleObjXSelf (.up ℤ) 0 (T.obj N)
  let n₀ := HomologicalComplex.singleObjXSelf (.up ℕ) 0 N
  let n₂ := HomologicalComplex.singleObjXSelf (.up ℕ) 0 (T.obj N)
  let i₀ := I.cochainComplexXIso 0 0 rfl
  let b₀ := B.cochainComplexXIso 0 0 rfl
  apply (cancel_epi a.inv).mp
  change a.inv ≫ _ = a.inv ≫ a.hom ≫ _
  rw [Iso.inv_hom_id_assoc]
  apply HomologicalComplex.from_single_hom_ext
  dsimp only [HomologicalComplex.comp_f]
  apply (cancel_epi a₁.inv).mp
  apply (cancel_mono b₀.hom).mp
  have ha : a.inv.f 0 = a₁.hom ≫ F.map a₀.inv :=
    HomologicalComplex.singleMapHomologicalComplex_inv_app_self F (.up ℤ) 0 N
  have hs : (s.map (α.hom.app N)).f 0 = a₁.hom ≫ α.hom.app N ≫ a₂.inv :=
    HomologicalComplex.single_map_f_self (.up ℤ) 0 _
  have hi : I.ι'.f 0 = a₀.hom ≫ I.ι.f 0 ≫ i₀.inv := I.ι'_f_zero
  have hb : B.ι'.f 0 = a₂.hom ≫ B.ι.f 0 ≫ b₀.inv := B.ι'_f_zero
  have hn := α.hom.naturality (I.ι'.f 0)
  have he := α.hom.naturality a₀.hom
  change (a₁.inv ≫ a.inv.f 0 ≫ F.map (I.ι'.f 0) ≫ c.f 0) ≫ b₀.hom =
    (a₁.inv ≫ (s.map (α.hom.app N)).f 0 ≫ B.ι'.f 0) ≫ b₀.hom
  simp only [Category.assoc, ha, hs, Iso.inv_hom_id_assoc]
  change c.f 0 ≫ b₀.hom = _ at hc
  rw [hc]
  -- The two sides now have the same component before the map into the resolution.
  rw [reassoc_of% hn, hi, hb]
  simp only [Functor.map_comp, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
    Category.comp_id]
  rw [← reassoc_of% he, ← F.map_comp_assoc, Iso.inv_hom_id, F.map_id, Category.id_comp,
    hB]
  simp only [Functor.map_comp, Category.assoc]
  have hn₀ : n₀.inv = 𝟙 N := rfl
  have hn₂ : n₂.hom = 𝟙 (T.obj N) := rfl
  have hk : T.map i₀.inv ≫ T.map i₀.hom = 𝟙 _ := by rw [← T.map_comp, i₀.inv_hom_id, T.map_id]
  change α.hom.app N ≫ T.map (I.ι.f 0) ≫ T.map i₀.inv ≫ T.map i₀.hom ≫ v =
    α.hom.app N ≫ n₂.hom ≫ T.map n₀.inv ≫ T.map (I.ι.f 0) ≫ v
  erw [reassoc_of% hk, hn₀, hn₂, T.map_id, Category.id_comp, Category.id_comp]

private theorem coefficientResolution_augmented {X : Scheme.{u}} {H : InternalMaps.{u}}
    {E W : X.Modules} (O : DualTensor H E) (I : InjectiveResolution W)
    [(internalHomFunctor E).Additive] [(internalHomFunctor E).PreservesHomology]
    [(internalHomFunctor E).PreservesInjectiveObjects] :
    letI := O.additive
    let F := O.homFunctor
    let T := internalHomFunctor E
    let B := mapResolution T I
    (F.mapHomologicalComplex (.up ℤ)).map I.ι' ≫ (coefficientResolutionIso O I).hom =
      (HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).hom.app W ≫
        (CochainComplex.singleFunctor X.Modules 0).map (O.objIso W).hom ≫ B.ι' := by
  letI := O.additive
  let T := internalHomFunctor E
  let B := mapResolution T I
  have hc := coefficientResolutionIso_component O I 0
  refine mapResolution_ι'_square (dualTensorToInternalHom O) I B
    (coefficientResolutionIso O I).hom (𝟙 _) ?_ ?_
  · simpa only [Category.comp_id] using! hc
  · change (((HomologicalComplex.singleMapHomologicalComplex T (.up ℕ) 0).inv.app W) ≫
      (T.mapHomologicalComplex (.up ℕ)).map I.ι).f 0 = _
    simp only [HomologicalComplex.comp_f, HomologicalComplex.singleMapHomologicalComplex_inv_app_self,
      Functor.mapHomologicalComplex_map_f, Functor.map_comp, Category.assoc, Category.comp_id]
    rfl

private theorem tensorModel_on_representative {k : Type u} [Field k]
    {p : P ⟶ Spec (CommRingCat.of k)} {n d : ℕ}
    (K : DualizingComparison (p := p) F G n d)
    (E : Z.Modules) (hE : IsFiniteLocallyFree E)
    (s : ℤ) (x : Γ((homModel S ((singleBounded Z 0).obj E) (asInjective L)).obj.X s, ⊤))
    (g : shapeSingle Z E ⟶ (asInjective L).obj⟦s⟧)
    (hx : let R := onOpenComplex (⊤ : Z.Opens)
      (S.sectionIso ⊤ (shapeSingle Z E) (asInjective L).obj).hom.f s x =
        (Cocycle.equivHomShift (R.map g ≫ (R.commShiftIso s).hom.app (asInjective L).obj)).val) :
    let O := K.dualTensor E hE
    let J := (asInjective L).obj
    ((K.tensorModel E hE).hom.f s ≫ (O.objIso (J.X s)).hom).app ⊤ x =
      (homToSheaf E (J.X s)).app (op ⊤)
        (restrictMap ((HomologicalComplex.singleObjXSelf (.up ℤ) 0 E).inv ≫ g.f 0 ≫
          (J.shiftFunctorObjXIso s 0 s (zero_add s).symm).hom) ⊤) := by
  let J := (asInjective L).obj
  let R := onOpenComplex (⊤ : Z.Opens)
  let B := shapeSingle Z E
  let z := Cocycle.equivHomShift (R.map g ≫ (R.commShiftIso s).hom.app J)
  let x' := (S.sectionIso ⊤ B J).inv.f s z.val
  have he : x = x' := by
    change (S.sectionIso ⊤ B J).hom.f s x = z.val at hx
    have h := (S.sectionIso ⊤ B J).hom_inv_id
    have hh := congrArg (fun f => f.f s) h
    simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f] at hh
    exact congr($hh x).symm.trans (congrArg (fun y => (S.sectionIso ⊤ B J).inv.f s y) hx)
  subst x
  dsimp only
  rw [K.tensorModel_component]
  erw [internalMap_eq]
  let π := (S.degreeIso B J s).hom ≫ Pi.π _ (⟨0, s, zero_add s⟩ : Triplet s)
  let a := g.f 0 ≫ (J.shiftFunctorObjXIso s 0 s (zero_add s).symm).hom
  let a₀ := (HomologicalComplex.singleObjXSelf (.up ℤ) 0 E).inv
  change (mapInternalHom a₀ (𝟙 (J.X s))).app ⊤ (π.app ⊤ x') = _
  have hp : π.app ⊤ x' = (homToSheaf _ _).app (op ⊤) (restrictMap a ⊤) :=
    sectionProjection_onChainMap S ⊤ s g ⟨0, s, zero_add s⟩
  rw [hp, mapInternalHom_section]
  rfl

private def shiftShortComplexMap {V : Type*} [Category* V] [Abelian V]
    {K L : CochainComplex V ℤ} {n d r s t : ℤ} (hs : n + r = s) (ht : d + r = t)
    (g : K⟦n⟧ ⟶ L⟦d⟧) : K.sc s ⟶ L.sc t :=
  (CochainComplex.shiftShortComplexFunctorIso V n r s hs).inv.app K ≫
    (HomologicalComplex.shortComplexFunctor V (.up ℤ) r).map g ≫
      (CochainComplex.shiftShortComplexFunctorIso V d r t ht).hom.app L

private theorem shiftShortComplexMap_component {V : Type*} [Category* V] [Abelian V]
    {K L : CochainComplex V ℤ} {n d r s t : ℤ} (hs : n + r = s) (ht : d + r = t)
    (g : K⟦n⟧ ⟶ L⟦d⟧) :
    (shiftShortComplexMap hs ht g).τ₂ =
      (K.shiftFunctorObjXIso n r s (by omega)).inv ≫
        g.f r ≫ (L.shiftFunctorObjXIso d r t (by omega)).hom := by
  rfl

/-- Cancel the augmenting quasi-isomorphism after comparing representatives
on the same shifted injective complex. -/
private theorem shiftedChainComposite_cancel {X : Scheme.{u}}
    {A J J' : Complex X} {W : X.Modules} {n d r s t : ℤ}
    (hs : n + r = s) (ht : d + r = t)
    (g : A ⟶ J⟦s⟧) (f : J⟦n⟧ ⟶ J'⟦d⟧) (a : shapeSingle X W ⟶ J')
    [QuasiIso a] (e : (DerivedCategory.Q.obj J)⟦n⟧ ≅ ((single X).obj W)⟦d⟧)
    (hf : (DerivedCategory.Q.commShiftIso n).inv.app J ≫ DerivedCategory.Q.map f ≫
      (DerivedCategory.Q.commShiftIso d).hom.app J' =
      e.hom ≫ (shiftFunctor _ d).map (DerivedCategory.Q.map a))
    (β : DerivedCategory.Q.obj A ⟶ ((single X).obj W)⟦t⟧)
    (hβ : β ≫ (shiftFunctor _ t).map (DerivedCategory.Q.map a) =
      ShiftedHom.map (shiftedChainComposite hs ht g f) DerivedCategory.Q) :
    ShiftedHom.map g DerivedCategory.Q =
      β ≫ (shiftFunctorAdd' _ d r t ht).hom.app _ ≫ (shiftFunctor _ r).map e.inv ≫
        (shiftFunctorAdd' _ n r s hs).inv.app _ := by
  let Q := DerivedCategory.Q (C := X.Modules)
  let Ns := shiftFunctorAdd' (DC X) n r s hs
  let Nd := shiftFunctorAdd' (DC X) d r t ht
  let R := shiftFunctor (DC X) r
  let U := shiftFunctor (DC X) t
  let v := Q.map a
  let k := Ns.hom.app (Q.obj J) ≫ R.map e.hom ≫ Nd.inv.app ((single X).obj W)
  have hv : IsIso v := by
    exact (DerivedCategory.isIso_Q_map_iff_quasiIso X.Modules a).2 inferInstance
  haveI : IsIso k := by dsimp only [k]; infer_instance
  have he : ShiftedHom.map (shiftedChainComposite hs ht g f) Q =
      ShiftedHom.map g Q ≫ k ≫ U.map v := by
    rw [map_shiftedChainComposite, hf, Functor.map_comp]
    have hn := Nd.inv.naturality v
    change R.map ((shiftFunctor (DC X) d).map v) ≫ Nd.inv.app (Q.obj J') =
      Nd.inv.app ((single X).obj W) ≫ U.map v at hn
    simp only [Category.assoc, k]
    erw [hn]
  apply (cancel_mono (k ≫ U.map v)).mp
  rw [← he, ← hβ]
  change β ≫ U.map v =
    (β ≫ Nd.hom.app _ ≫ R.map e.inv ≫ Ns.inv.app _) ≫ k ≫ U.map v
  simp only [k, Category.assoc]
  erw [Iso.inv_hom_id_app_assoc, ← R.map_comp_assoc, Iso.inv_hom_id, R.map_id,
    Category.id_comp, Iso.hom_inv_id_app_assoc]

/-- The cochain map representing the regular comparison followed by the
augmentation of the internal-Hom coefficient. -/
private def coefficientShiftMap {X : Scheme.{u}} {H : InternalMaps.{u}}
    {E W : X.Modules} (O : DualTensor H E) (I : InjectiveResolution W)
    [(internalHomFunctor E).Additive] [(internalHomFunctor E).PreservesHomology]
    [(internalHomFunctor E).PreservesInjectiveObjects] {V J : Complex X}
    (a : letI := O.additive
      V ⟶ (O.homFunctor.mapHomologicalComplex (.up ℤ)).obj J)
    (n d : ℤ) (φ : J⟦n⟧ ⟶ I.cochainComplex⟦d⟧) :
    V⟦n⟧ ⟶ (mapResolution (internalHomFunctor E) I).cochainComplex⟦d⟧ := by
  letI := O.additive
  let F := O.homFunctor.mapHomologicalComplex (.up ℤ)
  exact (shiftFunctor _ n).map a ≫ (F.commShiftIso n).inv.app J ≫ F.map φ ≫
    (F.commShiftIso d).hom.app I.cochainComplex ≫
      (shiftFunctor _ d).map (coefficientResolutionIso O I).hom

private theorem coefficientShiftMap_component {X : Scheme.{u}} {H : InternalMaps.{u}}
    {E W : X.Modules} (O : DualTensor H E) (I : InjectiveResolution W)
    [(internalHomFunctor E).Additive] [(internalHomFunctor E).PreservesHomology]
    [(internalHomFunctor E).PreservesInjectiveObjects] {V J : Complex X}
    (a : letI := O.additive
      V ⟶ (O.homFunctor.mapHomologicalComplex (.up ℤ)).obj J)
    {n d r s t : ℤ} (hs : n + r = s) (ht : d + r = t)
    (φ : J⟦n⟧ ⟶ I.cochainComplex⟦d⟧) :
    (shiftShortComplexMap hs ht (coefficientShiftMap O I a n d φ)).τ₂ =
      a.f s ≫ O.homFunctor.map ((J.shiftFunctorObjXIso n r s (by omega)).inv ≫
        φ.f r ≫ (I.cochainComplex.shiftFunctorObjXIso d r t (by omega)).hom) ≫
      (coefficientResolutionIso O I).hom.f t := by
  letI := O.additive
  rw [shiftShortComplexMap_component]
  obtain rfl : s = r + n := by omega
  obtain rfl : t = r + d := by omega
  simp only [coefficientShiftMap, HomologicalComplex.comp_f,
    CochainComplex.shiftFunctor_map_f', CochainComplex.shiftFunctorObjXIso,
    HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, Iso.refl_inv,
    Functor.mapHomologicalComplex_commShiftIso_hom_app_f,
    Functor.mapHomologicalComplex_commShiftIso_inv_app_f,
    Functor.mapHomologicalComplex_map_f, Category.assoc, Category.id_comp]
  erw [Category.id_comp, Category.id_comp, Category.comp_id]

/-- The coefficient seen by the Čech comparison is the zero component of
the same shifted composite that represents the derived morphism. -/
private theorem coefficientShiftMap_local {k : Type u} [Field k]
    {p : P ⟶ Spec (CommRingCat.of k)} {n d : ℕ}
    (K : DualizingComparison (p := p) F G n d)
    (E : Z.Modules) (hE : IsFiniteLocallyFree E)
    (I₀ : InjectiveResolution (ωZ i p d))
    [(internalHomFunctor E).Additive] [(internalHomFunctor E).PreservesHomology]
    [(internalHomFunctor E).PreservesInjectiveObjects]
    (r s : ℤ) (b : ℕ) (hs : (n : ℤ) + r = s) (hb : (d : ℤ) + r = (b : ℤ))
    (g : shapeSingle Z E ⟶ (asInjective L).obj⟦s⟧)
    (φ : (asInjective L).obj⟦(n : ℤ)⟧ ⟶ I₀.cochainComplex⟦(d : ℤ)⟧)
    (x : Γ((homModel S ((singleBounded Z 0).obj E) (asInjective L)).obj.X s, ⊤))
    (hx : let R := onOpenComplex (⊤ : Z.Opens)
      (S.sectionIso ⊤ (shapeSingle Z E) (asInjective L).obj).hom.f s x =
        (Cocycle.equivHomShift (R.map g ≫ (R.commShiftIso s).hom.app (asInjective L).obj)).val)
    (L₀ : LocalCoefficients E (I₀.cocomplex.X b) (internalHom E (I₀.cocomplex.X b)))
    (hL : IsInternalHomCoefficients L₀) :
    let O := K.dualTensor E hE
    let B := mapResolution (internalHomFunctor E) I₀
    let ψ := coefficientShiftMap O I₀ (K.tensorModel E hE).hom (n : ℤ) (d : ℤ) φ
    let f := shiftedChainComposite hs hb g φ
    L₀.toLocal ⊤ (((shiftShortComplexMap hs hb ψ).τ₂ ≫
        (B.cochainComplexXIso b b rfl).hom).app ⊤ x) =
      restrictMap ((HomologicalComplex.singleObjXSelf (.up ℤ) 0 E).inv ≫ f.f 0 ≫
        (I₀.cochainComplex.shiftFunctorObjXIso (b : ℤ) 0 (b : ℤ) (zero_add _).symm).hom ≫
        (I₀.cochainComplexXIso b b rfl).hom) ⊤ := by
  let O := K.dualTensor E hE
  let B := mapResolution (internalHomFunctor E) I₀
  let J := (asInjective L).obj
  let ψ := coefficientShiftMap O I₀ (K.tensorModel E hE).hom (n : ℤ) (d : ℤ) φ
  let f := shiftedChainComposite hs hb g φ
  let a₀ := (HomologicalComplex.singleObjXSelf (.up ℤ) 0 E).inv ≫ g.f 0 ≫
    (J.shiftFunctorObjXIso s 0 s (zero_add s).symm).hom
  let v := (J.shiftFunctorObjXIso (n : ℤ) r s (by omega)).inv ≫ φ.f r ≫
    (I₀.cochainComplex.shiftFunctorObjXIso (d : ℤ) r (b : ℤ) (by omega)).hom
  let w := (I₀.cochainComplexXIso b b rfl).hom
  have hf : (HomologicalComplex.singleObjXSelf (.up ℤ) 0 E).inv ≫ f.f 0 ≫
      (I₀.cochainComplex.shiftFunctorObjXIso (b : ℤ) 0 (b : ℤ) (zero_add _).symm).hom ≫ w =
        a₀ ≫ v ≫ w := by
    have hg : f.f 0 ≫
        (I₀.cochainComplex.shiftFunctorObjXIso (b : ℤ) 0 (b : ℤ) (zero_add _).symm).hom =
        g.f 0 ≫ (J.shiftFunctorObjXIso s 0 s (zero_add s).symm).hom ≫ v :=
      shiftedChainComposite_f hs hb g φ
    rw [reassoc_of% hg]
    simp only [a₀, Category.assoc]
  change L₀.toLocal ⊤ (((shiftShortComplexMap hs hb ψ).τ₂ ≫
    (B.cochainComplexXIso b b rfl).hom).app ⊤ x) = _
  have hψ : (shiftShortComplexMap hs hb ψ).τ₂ ≫ (B.cochainComplexXIso b b rfl).hom =
      (K.tensorModel E hE).hom.f s ≫ (O.objIso (J.X s)).hom ≫ H.map (𝟙 E) v ≫
        (internalHomFunctor E).map w := by
    rw [coefficientShiftMap_component, Category.assoc, Category.assoc,
      coefficientResolutionIso_component, reassoc_of% (O.homMap v)]
  have ha := tensorModel_on_representative K E hE s x g hx
  rw [hf, hψ]
  let q := ((K.tensorModel E hE).hom.f s ≫ (O.objIso (J.X s)).hom).app ⊤ x
  change L₀.toLocal ⊤
    (((internalHomFunctor E).map w).app ⊤ ((H.map (𝟙 E) v).app ⊤ q)) = _
  have hq : q = (homToSheaf E (J.X s)).app (op ⊤) (restrictMap a₀ ⊤) := ha
  erw [hq, internalMap_eq, mapInternalHom_section]
  change L₀.toLocal ⊤ ((mapInternalHom (𝟙 E) w).app ⊤ _) = _
  erw [mapInternalHom_section, hL]
  rfl

private theorem compare_representative_with_beta {k : Type u} [Field k]
    {p : P ⟶ Spec (CommRingCat.of k)} {n d : ℕ}
    (K : DualizingComparison (p := p) F G n d) (E : Z.Modules)
    (I₀ : InjectiveResolution (ωZ i p d)) (r : ℤ) (b : ℕ)
    (hb : (d : ℤ) + r = (b : ℤ)) :
    let s := (n : ℤ) + r
    let B := (singleBounded Z 0).obj E
    let J := asInjective L
    let Q := DerivedCategory.Q (C := Z.Modules)
    ∀ (z : ((moduleSections (⊤ : Z.Opens)).obj (homModel S B J).obj).cycles s)
      (g : shapeSingle Z E ⟶ J.obj⟦s⟧)
      (φ : J.obj⟦(n : ℤ)⟧ ⟶ I₀.cochainComplex⟦(d : ℤ)⟧)
      (_hφ : (Q.commShiftIso (n : ℤ)).inv.app J.obj ≫ Q.map φ ≫
          (Q.commShiftIso (d : ℤ)).hom.app I₀.cochainComplex =
        K.shifted.hom ≫ (shiftFunctor _ (d : ℤ)).map (Q.map I₀.ι'))
      (β : (single Z).obj E ⟶ ((single Z).obj (ωZ i p d))⟦(b : ℤ)⟧)
      (_hβ : β ≫ (shiftFunctor _ (b : ℤ)).map (Q.map I₀.ι') =
        ShiftedHom.map (shiftedChainComposite rfl hb g φ) Q),
      let V := (moduleSections (⊤ : Z.Opens)).obj (homModel S B J).obj
      let R := onOpenComplex (⊤ : Z.Opens)
      let c := Cocycle.equivHomShift (R.map g ≫ (R.commShiftIso s).hom.app J.obj)
      let e := modelAbelianHomology S ⊤ B.obj J.obj s
      let w := (CochainComplex.HomComplex.homologyAddEquiv (R.obj B.obj) (R.obj J.obj) s).symm
        (CohomologyClass.mk c)
      e.hom (V.homologyπ s z) = w →
      C.comparison ⊤ ((boundedQ Z).obj B) ((injectiveQ Z).obj J) s
        (modelSectionMap D ⊤ B J s (V.homologyπ s z)) =
        restrictMorph ⊤ s (β ≫ (shiftFunctorAdd' _ (d : ℤ) r (b : ℤ) hb).hom.app _ ≫
          (shiftFunctor _ r).map K.shifted.inv ≫ (shiftFunctorAdd _ (n : ℤ) r).inv.app _ ≫
          (shiftFunctor _ s).map (injectiveQIso J).inv) := by
  intro s B J Q z g φ hφ β hβ V R c e w hz
  have h := comparison_onChainMap C (⊤ : Z.Opens) B J s g
  have hh : V.homologyπ s z = e.inv w := by
    have hId := e.hom_inv_id
    exact (congr($hId (V.homologyπ s z))).symm.trans (congrArg (fun x => e.inv x) hz)
  rw [hh]
  refine h.trans ?_
  have hg := shiftedChainComposite_cancel (s := s) (t := (b : ℤ)) rfl hb g φ
    I₀.ι' K.shifted hφ β hβ
  have ha := congrArg (fun f => restrictMorph (⊤ : Z.Opens) s
    (f ≫ (shiftFunctor _ s).map (injectiveQIso J).inv)) hg
  dsimp only [s] at ha ⊢
  simpa only [ShiftedHom.map, Category.assoc, shiftFunctorAdd'_eq_shiftFunctorAdd] using! ha

open Specs.SchemeFoundations.RegularEmbeddingSchemeScalarTransport (mapBetweenShifts)

private theorem mapBetweenShifts_comp {V W Y : Type*} [Category* V] [Category* W] [Category* Y]
    [HasShift V ℤ] [HasShift W ℤ] [HasShift Y ℤ]
    (F : V ⥤ W) (G : W ⥤ Y) [F.CommShift ℤ] [G.CommShift ℤ]
    {K L : V} {n d : ℤ} (f : K⟦n⟧ ⟶ L⟦d⟧) :
    mapBetweenShifts (F ⋙ G) f = mapBetweenShifts G (mapBetweenShifts F f) := by
  simp only [mapBetweenShifts, Functor.commShiftIso_comp_hom_app,
    Functor.commShiftIso_comp_inv_app, Functor.comp_map, Functor.comp_obj, Functor.map_comp,
    Category.assoc]

private theorem mapBetweenShifts_sandwich {V W : Type*} [Category* V] [Category* W]
    [HasShift V ℤ] [HasShift W ℤ] (F : V ⥤ W) [F.CommShift ℤ]
    {K K' L L' : V} {n d : ℤ} (f : K⟦n⟧ ⟶ L⟦d⟧) (a : K' ⟶ K) (c : L ⟶ L') :
    mapBetweenShifts F ((shiftFunctor V n).map a ≫ f ≫ (shiftFunctor V d).map c) =
      (shiftFunctor W n).map (F.map a) ≫ mapBetweenShifts F f ≫
        (shiftFunctor W d).map (F.map c) := by
  simp only [mapBetweenShifts, Functor.map_comp, Category.assoc,
    Functor.commShiftIso_inv_naturality_assoc]
  rw [F.commShiftIso_hom_naturality]

open private shiftedCoefficientIso from MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.RegularEmbeddingSchemeCechClass

set_option maxHeartbeats 500000 in
private theorem coefficientShiftMap_localized {X : Scheme.{u}} {H : InternalMaps.{u}}
    {E W : X.Modules} (O : DualTensor H E) (I : InjectiveResolution W)
    [(internalHomFunctor E).Additive] [(internalHomFunctor E).PreservesHomology]
    [(internalHomFunctor E).PreservesInjectiveObjects] {V J : Complex X}
    (a : letI := O.additive
      V ⟶ (O.homFunctor.mapHomologicalComplex (.up ℤ)).obj J)
    (n d : ℕ) (χ : (DerivedCategory.Q.obj J)⟦(n : ℤ)⟧ ≅ ((single X).obj W)⟦(d : ℤ)⟧)
    (φ : J⟦(n : ℤ)⟧ ⟶ I.cochainComplex⟦(d : ℤ)⟧)
    (hφ : mapBetweenShifts DerivedCategory.Q φ =
      χ.hom ≫ (shiftFunctor _ (d : ℤ)).map (DerivedCategory.Q.map I.ι')) :
    letI := O.additive
    letI := O.exactLimits
    letI := O.exactColimits
    let Q := DerivedCategory.Q (C := X.Modules)
    let ε := (CochainComplex.singleFunctor X.Modules 0).map (O.iso W).hom ≫
      (mapResolution (internalHomFunctor E) I).ι'
    (shiftFunctor _ (n : ℤ)).map (Q.map a ≫ O.homFunctor.mapDerivedCategoryFactors.inv.app J) ≫
        (shiftedCoefficientIso χ O).hom ≫ (shiftFunctor _ (d : ℤ)).map (Q.map ε) =
      mapBetweenShifts Q (coefficientShiftMap O I a n d φ) := by
  letI := O.additive
  letI := O.exactLimits
  letI := O.exactColimits
  let Q := DerivedCategory.Q (C := X.Modules)
  let F := O.homFunctor
  let F₀ := F.mapHomologicalComplex (.up ℤ)
  let F₁ := F.mapDerivedCategory
  let e := F.mapDerivedCategoryFactors
  let aₛ := (F.mapDerivedCategorySingleFunctor 0).app W
  let c := (coefficientResolutionIso O I).hom
  let B := mapResolution (internalHomFunctor E) I
  let T := CochainComplex.singleFunctor X.Modules 0
  let ε := T.map (O.iso W).hom ≫ B.ι'
  let Rn := shiftFunctor (DC X) (n : ℤ)
  let Rd := shiftFunctor (DC X) (d : ℤ)
  let J' := I.cochainComplex
  let Wa := (single X).obj W
  let bₛ := (F.mapCochainComplexSingleFunctor 0).app W
  let η := (single X).map (O.objIso W ≪≫ (O.iso W).symm).hom
  have hc : F₀.map I.ι' ≫ c = bₛ.hom ≫ T.map (O.objIso W).hom ≫ B.ι' :=
    coefficientResolution_augmented O I
  have hn : F₁.map (Q.map I.ι') ≫ e.hom.app J' =
      e.hom.app (shapeSingle X W) ≫ Q.map (F₀.map I.ι') :=
    F.mapDerivedCategoryFactors_hom_naturality I.ι'
  have hsingle : e.inv.app (shapeSingle X W) ≫ aₛ.hom = Q.map bₛ.hom :=
    F.mapDerivedCategoryFactors_inv_app_mapDerivedCategorySingleFunctor_hom_app W
  have hε : aₛ.hom ≫ η ≫ Q.map ε =
      F₁.map (Q.map I.ι') ≫ e.hom.app J' ≫ Q.map c := by
    have hσ : η ≫ Q.map ε = Q.map (T.map (O.objIso W).hom ≫ B.ι') := by
      change Q.map (T.map ((O.objIso W).hom ≫ (O.iso W).inv)) ≫
        Q.map (T.map (O.iso W).hom ≫ B.ι') = _
      rw [← Q.map_comp, ← T.map_comp_assoc, Category.assoc, Iso.inv_hom_id,
        Category.comp_id]
    have hu : aₛ.hom = e.hom.app (shapeSingle X W) ≫ Q.map bₛ.hom := by
      erw [← hsingle, Iso.hom_inv_id_app_assoc]
    calc
      _ = e.hom.app (shapeSingle X W) ≫ Q.map (bₛ.hom ≫ T.map (O.objIso W).hom ≫ B.ι') := by
        rw [hσ, hu]
        simp only [Q.map_comp, Category.assoc]
      _ = e.hom.app (shapeSingle X W) ≫ Q.map (F₀.map I.ι' ≫ c) :=
        congrArg (fun f => e.hom.app (shapeSingle X W) ≫ Q.map f) hc.symm
      _ = _ := by
        rw [Q.map_comp]
        exact ((reassoc_of% hn) (Q.map c)).symm
  have hf := exactFunctor_shiftedChainMap F (n : ℤ) (d : ℤ) φ
  change Rn.map (e.inv.app J) ≫ (F₁.commShiftIso (n : ℤ)).inv.app (Q.obj J) ≫
      F₁.map (mapBetweenShifts Q φ) ≫ (F₁.commShiftIso (d : ℤ)).hom.app (Q.obj J') ≫
        Rd.map (e.hom.app J') =
      mapBetweenShifts Q (mapBetweenShifts F₀ φ) at hf
  rw [hφ, F₁.map_comp, Category.assoc, F₁.commShiftIso_hom_naturality_assoc] at hf
  have hf' := congrArg (fun f => Rn.map (Q.map a) ≫ f ≫ Rd.map (Q.map c)) hf
  simp only [Category.assoc] at hf'
  change Rn.map (Q.map a ≫ e.inv.app J) ≫ (shiftedCoefficientIso χ O).hom ≫ Rd.map (Q.map ε) = _
  have hχ : (shiftedCoefficientIso χ O).hom =
      (F₁.commShiftIso (n : ℤ)).inv.app (Q.obj J) ≫ F₁.map χ.hom ≫
        (F₁.commShiftIso (d : ℤ)).hom.app Wa ≫ Rd.map (aₛ.hom ≫ η) := rfl
  rw [hχ, Rn.map_comp]
  simp only [Category.assoc, ← Rd.map_comp]
  rw [hε]
  simp only [Functor.map_comp]
  erw [hf']
  exact (mapBetweenShifts_sandwich Q (mapBetweenShifts F₀ φ) a c).symm

private theorem mapBetweenShifts_preimage {V W : Type*} [Category* V] [Category* W]
    [HasShift V ℤ] [HasShift W ℤ] (F : V ⥤ W) [F.CommShift ℤ] [F.Full]
    {K L : V} {n d : ℤ} (f : (F.obj K)⟦n⟧ ⟶ (F.obj L)⟦d⟧) :
    mapBetweenShifts F (F.preimage ((F.commShiftIso n).hom.app K ≫ f ≫
      (F.commShiftIso d).inv.app L)) = f := by
  simp only [mapBetweenShifts, Functor.map_preimage, Category.assoc, Iso.inv_hom_id_app_assoc,
    Iso.inv_hom_id_app]
  erw [Category.comp_id]

private def resolutionAugmentationPlus {V : Type*} [Category* V] [Abelian V]
    {M : V} (I : InjectiveResolution M) :
    (DerivedCategory.Plus.singleFunctor V 0).obj M ⟶
      DerivedCategory.Plus.Q.obj (natResolutionPlus I) :=
  DerivedCategory.Plus.Q.map (natResolutionPlusι I)

private theorem mapBetweenShifts_naturality {V W : Type*} [Category* V] [Category* W]
    [HasShift V ℤ] [HasShift W ℤ] {F G : V ⥤ W} [F.CommShift ℤ] [G.CommShift ℤ]
    (α : F ⟶ G) [NatTrans.CommShift α ℤ]
    {K L : V} {n d : ℤ} (f : K⟦n⟧ ⟶ L⟦d⟧) :
    (shiftFunctor W n).map (α.app K) ≫ mapBetweenShifts G f =
      mapBetweenShifts F f ≫ (shiftFunctor W d).map (α.app L) := by
  have h := α.shift_app n K
  change (shiftFunctor W n).map (α.app K) = (F.commShiftIso n).inv.app K ≫
    α.app (K⟦n⟧) ≫ (G.commShiftIso n).hom.app K at h
  simp only [mapBetweenShifts, h, Category.assoc, Iso.hom_inv_id_app_assoc]
  erw [← α.naturality_assoc f, α.shift_app_comm]

private theorem mapBetweenShifts_injective {V W : Type*} [Category* V] [Category* W]
    [HasShift V ℤ] [HasShift W ℤ] (F : V ⥤ W) [F.CommShift ℤ] [F.Faithful]
    {K L : V} {n d : ℤ} {f g : K⟦n⟧ ⟶ L⟦d⟧}
    (h : mapBetweenShifts F f = mapBetweenShifts F g) : f = g := by
  apply F.map_injective
  exact (cancel_mono ((F.commShiftIso d).hom.app L)).mp
    ((cancel_epi ((F.commShiftIso n).inv.app K)).mp h)

private def liftBetweenShifts {X : Scheme.{u}}
    {K L : CochainComplex.Plus X.Modules} {n d : ℤ} (f : K.obj⟦n⟧ ⟶ L.obj⟦d⟧) :
    K⟦n⟧ ⟶ L⟦d⟧ :=
  let j := CochainComplex.Plus.ι X.Modules
  j.preimage ((j.commShiftIso n).hom.app K ≫ f ≫ (j.commShiftIso d).inv.app L)

private theorem mapBetweenShifts_liftBetweenShifts {X : Scheme.{u}}
    {K L : CochainComplex.Plus X.Modules} {n d : ℤ} (f : K.obj⟦n⟧ ⟶ L.obj⟦d⟧) :
    mapBetweenShifts (CochainComplex.Plus.ι X.Modules) (liftBetweenShifts f) = f :=
  mapBetweenShifts_preimage (CochainComplex.Plus.ι X.Modules) f

private theorem mapBetweenShifts_quotientPlus {X : Scheme.{u}}
    {K L : CochainComplex.Plus X.Modules} {n d : ℤ} (f : K.obj⟦n⟧ ⟶ L.obj⟦d⟧) :
    mapBetweenShifts DerivedCategory.Plus.ι
      (mapBetweenShifts DerivedCategory.Plus.Q (liftBetweenShifts f)) =
      mapBetweenShifts DerivedCategory.Q f := by
  let j := CochainComplex.Plus.ι X.Modules
  let q := DerivedCategory.Plus.Q (C := X.Modules)
  let Q := DerivedCategory.Q (C := X.Modules)
  let k := DerivedCategory.Plus.ι (C := X.Modules)
  let a := DerivedCategory.Plus.QCompιIso X.Modules
  rw [← mapBetweenShifts_comp]
  have h := mapBetweenShifts_naturality a.hom (liftBetweenShifts f)
  change (shiftFunctor _ n).map (𝟙 (Q.obj K.obj)) ≫ mapBetweenShifts (j ⋙ Q) (liftBetweenShifts f) =
    mapBetweenShifts (q ⋙ k) (liftBetweenShifts f) ≫ (shiftFunctor _ d).map (𝟙 (Q.obj L.obj)) at h
  erw [(shiftFunctor _ n).map_id, (shiftFunctor _ d).map_id, Category.id_comp,
    Category.comp_id, mapBetweenShifts_comp, mapBetweenShifts_liftBetweenShifts] at h
  exact h.symm

private theorem mapBetweenShifts_comp_right {V W : Type*} [Category* V] [Category* W]
    [HasShift V ℤ] [HasShift W ℤ] (F : V ⥤ W) [F.CommShift ℤ]
    {K L L' : V} {n d : ℤ} (f : K⟦n⟧ ⟶ L⟦d⟧) (c : L ⟶ L') :
    mapBetweenShifts F (f ≫ (shiftFunctor V d).map c) =
      mapBetweenShifts F f ≫ (shiftFunctor W d).map (F.map c) := by
  simp only [mapBetweenShifts, Functor.map_comp, Category.assoc]
  rw [F.commShiftIso_hom_naturality]

private theorem mapBetweenShifts_comp_left {V W : Type*} [Category* V] [Category* W]
    [HasShift V ℤ] [HasShift W ℤ] (F : V ⥤ W) [F.CommShift ℤ]
    {K K' L : V} {n d : ℤ} (f : K⟦n⟧ ⟶ L⟦d⟧) (a : K' ⟶ K) :
    mapBetweenShifts F ((shiftFunctor V n).map a ≫ f) =
      (shiftFunctor W n).map (F.map a) ≫ mapBetweenShifts F f := by
  simp only [mapBetweenShifts, Functor.map_comp, Category.assoc]
  rw [F.commShiftIso_inv_naturality_assoc]

set_option maxHeartbeats 500000 in
private theorem schemeComparison_augmented {k : Type u} [Field k]
    {p : P ⟶ Spec (CommRingCat.of k)} {n d : ℕ}
    (K : DualizingComparison (p := p) F G n d)
    (E : Z.Modules) (hE : IsFiniteLocallyFree E) (I₀ : InjectiveResolution (ωZ i p d))
    [(internalHomFunctor E).Additive] [(internalHomFunctor E).PreservesHomology]
    [(internalHomFunctor E).PreservesInjectiveObjects]
    (φ : (asInjective L).obj⟦(n : ℤ)⟧ ⟶ I₀.cochainComplex⟦(d : ℤ)⟧)
    (hφ : mapBetweenShifts DerivedCategory.Q φ =
      K.shifted.hom ≫ (shiftFunctor _ (d : ℤ)).map (DerivedCategory.Q.map I₀.ι')) :
    let O := K.dualTensor E hE
    let B₀ := mapResolution (internalHomFunctor E) I₀
    let B := (singleBounded Z 0).obj E
    let ψ := coefficientShiftMap O I₀ (K.tensorModel E hE).hom (n : ℤ) (d : ℤ) φ
    let ψP := liftBetweenShifts (K := homModel S B (asInjective L)) (L := natResolutionPlus B₀) ψ
    let a := (stalk Z).map (O.iso (ωZ i p d)).hom ≫ resolutionAugmentationPlus B₀
    (schemeComparison K E hE).hom ≫ (shiftFunctor _ (d : ℤ)).map a =
      (shiftFunctor _ (n : ℤ)).map ((D.model Z).hom.app (op B, asInjective L)) ≫
        mapBetweenShifts DerivedCategory.Plus.Q ψP := by
  let O := K.dualTensor E hE
  let B₀ := mapResolution (internalHomFunctor E) I₀
  let B := (singleBounded Z 0).obj E
  let J := asInjective L
  let V := homModel S B J
  let ψ := coefficientShiftMap O I₀ (K.tensorModel E hE).hom (n : ℤ) (d : ℤ) φ
  let ψP := liftBetweenShifts (K := V) (L := natResolutionPlus B₀) ψ
  let a := (stalk Z).map (O.iso (ωZ i p d)).hom ≫ resolutionAugmentationPlus B₀
  let e := (D.model Z).hom.app (op B, J)
  let j := DerivedCategory.Plus.ι (C := Z.Modules)
  let Q := DerivedCategory.Q (C := Z.Modules)
  let q := DerivedCategory.Plus.Q (C := Z.Modules)
  let m := rHomModel D B J
  let z := (stalk Z).obj (tensor (dual E) (ωZ i p d))
  let Rn := shiftFunctor (DC Z) (n : ℤ)
  let Rd := shiftFunctor (DC Z) (d : ℤ)
  letI := O.additive
  letI := O.exactLimits
  letI := O.exactColimits
  have hσ : mapBetweenShifts j (schemeComparison K E hE).hom =
      Rn.map (j.map e ≫ Q.map (K.tensorModel E hE).hom ≫
        O.homFunctor.mapDerivedCategoryFactors.inv.app J.obj) ≫
        (shiftedCoefficientIso K.shifted O).hom := by
    dsimp only [mapBetweenShifts, schemeComparison, Functor.preimageIso_hom]
    rw [Functor.map_preimage]
    simp only [Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc,
      DerivedCategory.Plus.QCompιIso_hom_app]
    change (j.commShiftIso (n : ℤ)).inv.app m ≫ (j.commShiftIso (n : ℤ)).hom.app m ≫
      Rn.map (j.map e ≫ 𝟙 (Q.obj V.obj) ≫ Q.map (K.tensorModel E hE).hom ≫
        O.homFunctor.mapDerivedCategoryFactors.inv.app J.obj) ≫
      (shiftedCoefficientIso K.shifted O).hom ≫
        (j.commShiftIso (d : ℤ)).inv.app z ≫ (j.commShiftIso (d : ℤ)).hom.app z = _
    erw [Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app, Category.comp_id, Category.id_comp]
  have ha : j.map a = Q.map ((CochainComplex.singleFunctor Z.Modules 0).map
      (O.iso (ωZ i p d)).hom ≫ B₀.ι') := by
    rw [Functor.map_comp, Q.map_comp]
    rfl
  have hs := coefficientShiftMap_localized O I₀ (K.tensorModel E hE).hom n d K.shifted φ hφ
  apply mapBetweenShifts_injective j
  change mapBetweenShifts j ((schemeComparison K E hE).hom ≫ (shiftFunctor _ (d : ℤ)).map a) =
    mapBetweenShifts j ((shiftFunctor _ (n : ℤ)).map e ≫ mapBetweenShifts q ψP)
  rw [mapBetweenShifts_comp_right, mapBetweenShifts_comp_left, hσ, ha]
  rw [mapBetweenShifts_quotientPlus (K := V) (L := natResolutionPlus B₀) ψ]
  rw [Rn.map_comp]
  simp only [Category.assoc]
  erw [hs]

open Specs.SchemeFoundations.RegularEmbeddingSchemeCechResolutionClass
  (betaFromResolutionCycleType)
open Specs.SchemeFoundations.RegularEmbeddingSchemeScalarTransport
  (transportSectionCycleType reindexedHomologyMap)

private theorem sectionCohomology_transport {k : Type u} [Field k] {X : Scheme.{u}}
    (q : X ⟶ Spec (CommRingCat.of k)) (b : ℕ) {N M : X.Modules} (δ : N ⟶ M)
    {L : DerivedCategory.Plus X.Modules} (a : (stalk X).obj M ⟶ L)
    (y : (baseCohomologyValue q ⊤ b).obj N) :
    let R := (globalSections q).rightDerivedFunctorPlus
    let H := DerivedCategory.Plus.homologyFunctor (ModuleCat.{u} (CommRingCat.of k)) (b : ℤ)
    H.map (R.map ((stalk X).map δ ≫ a)) ((sectionCohomology q b).inv.app N y) =
      H.map (R.map a) ((sectionCohomology q b).inv.app M ((baseCohomologyValue q ⊤ b).map δ y)) := by
  let R := (globalSections q).rightDerivedFunctorPlus
  let H := DerivedCategory.Plus.homologyFunctor (ModuleCat.{u} (CommRingCat.of k)) (b : ℤ)
  have h : (baseCohomologyValue q ⊤ b).map δ ≫ (sectionCohomology q b).inv.app M =
      (sectionCohomology q b).inv.app N ≫ H.map (R.map ((stalk X).map δ)) :=
    (sectionCohomology q b).inv.naturality δ
  change H.map (R.map ((stalk X).map δ ≫ a)) ((sectionCohomology q b).inv.app N y) = _
  rw [R.map_comp, H.map_comp]
  exact congrArg (fun z => H.map (R.map a) z) (congr($h y)).symm

private theorem schemeClass_reindexed {k : Type u} [Field k] {X : Scheme.{u}}
    (q : X ⟶ Spec (CommRingCat.of k)) {H : InternalMaps.{u}} {S : SignedModel H}
    (D : DerivedModel H S) (B : BoundedComplex X) (J : InjectiveComplex X)
    {V' M : DerivedCategory.Plus X.Modules} (a : V' ⟶ M)
    {n d r s b : ℤ} (hs : n + r = s) (hb : d + r = b)
    (σ : (rHomModel D B J)⟦n⟧ ⟶ V'⟦d⟧)
    (t : ((moduleSections (⊤ : X.Opens)).obj (homModel S B J).obj).homology s) :
    let V := (moduleSections (⊤ : X.Opens)).obj (homModel S B J).obj
    let scal := baseScalars q (⊤ : X.Opens)
    letI : scal.Additive := by unfold scal baseScalars; infer_instance
    letI : PreservesFiniteLimits scal := by unfold scal baseScalars; infer_instance
    letI : PreservesFiniteColimits scal := by unfold scal baseScalars; infer_instance
    let H := HScalar (CommRingCat.of k)
    let Hplus := DerivedCategory.Plus.homologyFunctor (ModuleCat.{u} (CommRingCat.of k))
    let Z₁ := baseSections q
    let F := globalSections q
    let R := F.rightDerivedFunctorPlus
    let e := (D.model X).app (op B, J)
    (Hplus b).map (R.map a)
      ((H 0).shiftMap (((Z₁.commShiftIso n).inv.app (rHomModel D B J)) ≫
        (show ShiftedHom ((rHomModel D B J)⟦n⟧) V' d from σ).map Z₁) r b hb
        (((H 0).shiftIso n r s hs).inv.app (Z₁.obj (rHomModel D B J)) (schemeClass q D B J s t))) =
      (((V.sc s).mapHomologyIso scal).inv ≫ sectionHomologyUnit F (homModel S B J) s ≫
        (H s).map (Z₁.map e.inv) ≫ reindexedHomologyMap (H 0) hs hb (mapBetweenShifts Z₁ σ) ≫
        (Hplus b).map (R.map a)) t := by
  rfl

/-- Transport the specified scalar class to a cycle in the coefficient resolution. -/
private theorem schemeClass_transport (transport : transportSectionCycleType.{u})
    {k : Type u} [Field k] {X : Scheme.{u}} (q : X ⟶ Spec (CommRingCat.of k))
    {H : InternalMaps.{u}} {S : SignedModel H} (D : DerivedModel H S)
    (B : BoundedComplex X) (J : InjectiveComplex X) {N M : X.Modules}
    {L : CochainComplex.Plus X.Modules} (δ : N ⟶ M)
    (a : (stalk X).obj M ⟶ DerivedCategory.Plus.Q.obj L)
    {n d r s : ℤ} {b : ℕ} (hs : n + r = s) (hb : d + r = (b : ℤ))
    (σ : (rHomModel D B J)⟦n⟧ ⟶ ((stalk X).obj N)⟦d⟧)
    (ψ : (homModel S B J)⟦n⟧ ⟶ L⟦d⟧)
    (hψ : σ ≫ (shiftFunctor _ d).map ((stalk X).map δ ≫ a) =
      (shiftFunctor _ n).map ((D.model X).hom.app (op B, J)) ≫
        mapBetweenShifts DerivedCategory.Plus.Q ψ)
    (z : ((moduleSections (⊤ : X.Opens)).obj (homModel S B J).obj).cycles s)
    (y : (baseCohomologyValue q ⊤ b).obj N)
    (ht :
      let Z₁ := baseSections q
      let H₀ := HScalar (CommRingCat.of k) 0
      let V := (moduleSections (⊤ : X.Opens)).obj (homModel S B J).obj
      H₀.shiftMap ((Z₁.commShiftIso n).inv.app (rHomModel D B J) ≫
          (show ShiftedHom ((rHomModel D B J)⟦n⟧) ((stalk X).obj N) d from σ).map Z₁) r (b : ℤ) hb
        ((H₀.shiftIso n r s hs).inv.app (Z₁.obj (rHomModel D B J))
          (schemeClass q D B J s (V.homologyπ s z))) =
        (sectionCohomology q b).inv.app N y) :
    let F := globalSections q
    let R := F.rightDerivedFunctorPlus
    let H := DerivedCategory.Plus.homologyFunctor (ModuleCat.{u} (CommRingCat.of k)) (b : ℤ)
    let A := (F.mapHomologicalComplex (.up ℤ)).obj L.obj
    let K := homModel S B J
    let C := (moduleSections (⊤ : X.Opens)).obj K.obj
    let ψ₀ := mapBetweenShifts (CochainComplex.Plus.ι X.Modules) ψ
    ∃ z' : A.cycles (b : ℤ), A.iCycles (b : ℤ) z' =
      (F.map ((K.obj.shiftFunctorObjXIso n r s (by omega)).inv ≫ ψ₀.f r ≫
        (L.obj.shiftFunctorObjXIso d r (b : ℤ) (by omega)).hom)) (C.iCycles s z) ∧
      sectionHomologyUnit F L (b : ℤ) (A.homologyπ (b : ℤ) z') =
        H.map (R.map a) ((sectionCohomology q b).inv.app M
          ((baseCohomologyValue q ⊤ b).map δ y)) := by
  let e := (D.model X).app (op B, J)
  let c := (stalk X).map δ ≫ a
  let R := (globalSections q).rightDerivedFunctorPlus
  let H := DerivedCategory.Plus.homologyFunctor (ModuleCat.{u} (CommRingCat.of k)) (b : ℤ)
  obtain ⟨z', hLoc, hTrans⟩ := transport q e c hs hb σ ψ hψ z
  refine ⟨z', hLoc, hTrans.symm.trans ?_⟩
  have h := schemeClass_reindexed q D B J c hs hb σ
    (((moduleSections (⊤ : X.Opens)).obj (homModel S B J).obj).homologyπ s z)
  exact h.symm.trans ((congrArg (H.map (R.map c)) ht).trans (sectionCohomology_transport q b δ a y))

set_option maxHeartbeats 500000 in
/-- Evaluate the transported cycle using its component in the shifted resolution. -/
private theorem beta_after_transport {k : Type u} [Field k]
    {p : P ⟶ Spec (CommRingCat.of k)} {n d : ℕ}
    (hBeta : betaFromResolutionCycleType.{u})
    (K : DualizingComparison (p := p) F G n d)
    (E : Z.Modules) (hE : IsFiniteLocallyFree E)
    (I₀ : InjectiveResolution (ωZ i p d))
    [(internalHomFunctor E).Additive] [(internalHomFunctor E).PreservesHomology]
    [(internalHomFunctor E).PreservesInjectiveObjects]
    {J₀ : Type u} [LinearOrder J₀] {U : J₀ → Z.Opens}
    {eČ : CohomologyComparison (i ≫ p) U} {hW : (ωZ i p d).IsQuasicoherent}
    (T : EvaluationPairing (i ≫ p) U eČ E (ωZ i p d) hW)
    (locals : ∀ N : Z.Modules, LocalCoefficients E N (internalHom E N))
    (hlocals : ∀ N, IsInternalHomCoefficients (locals N))
    (hc : IsCanonicalComparison (i ≫ p) U I₀ (mapResolution (internalHomFunctor E) I₀)
      (fun j ↦ locals (I₀.cocomplex.X j)) (eČ _ T.hD) T.beta)
    (r : ℤ) (b : ℕ) (hb : (d : ℤ) + r = (b : ℤ))
    (y' : (baseCohomologyValue (i ≫ p) ⊤ b).obj (internalHom E (ωZ i p d))) :
    let s := (n : ℤ) + r
    let hs : (n : ℤ) + r = s := rfl
    let B := (singleBounded Z 0).obj E
    let J := asInjective L
    let Q := DerivedCategory.Q (C := Z.Modules)
    let V := homModel S B J
    let A₀ := (moduleSections (⊤ : Z.Opens)).obj V.obj
    let q := i ≫ p
    let Sec := globalSections q
    let B₀ := mapResolution (internalHomFunctor E) I₀
    let J₀s := (Sec.mapHomologicalComplex (.up ℤ)).obj B₀.cochainComplex
    let a := DerivedCategory.Plus.Q.map (natResolutionPlusι B₀)
    let Hpl := DerivedCategory.Plus.homologyFunctor (ModuleCat.{u} (CommRingCat.of k))
    ∀ (z : A₀.cycles s) (z' : J₀s.cycles (b : ℤ)) (g : shapeSingle Z E ⟶ J.obj⟦s⟧)
      (φ : J.obj⟦(n : ℤ)⟧ ⟶ I₀.cochainComplex⟦(d : ℤ)⟧)
      (ψp : V⟦(n : ℤ)⟧ ⟶ (natResolutionPlus B₀)⟦(d : ℤ)⟧),
      let ψ := coefficientShiftMap (K.dualTensor E hE) I₀ (K.tensorModel E hE).hom
        (n : ℤ) (d : ℤ) φ
      mapBetweenShifts (CochainComplex.Plus.ι Z.Modules) ψp = ψ →
      (J₀s.iCycles (b : ℤ) z' =
        (Sec.map ((V.obj.shiftFunctorObjXIso (n : ℤ) r s (by omega)).inv ≫
          (mapBetweenShifts (CochainComplex.Plus.ι Z.Modules) ψp).f r ≫
          (B₀.cochainComplex.shiftFunctorObjXIso (d : ℤ) r (b : ℤ) (by omega)).hom))
          (A₀.iCycles s z)) →
      (let R := onOpenComplex (⊤ : Z.Opens)
       (S.sectionIso ⊤ (shapeSingle Z E) (asInjective L).obj).hom.f s (A₀.iCycles s z) =
         (Cocycle.equivHomShift
          (R.map g ≫ (R.commShiftIso s).hom.app (asInjective L).obj)).val) →
      sectionHomologyUnit Sec (natResolutionPlus B₀) (b : ℤ) (J₀s.homologyπ (b : ℤ) z') =
          (Hpl (b : ℤ)).map (Sec.rightDerivedFunctorPlus.map a) ((sectionCohomology q b).inv.app
            (internalHom E (ωZ i p d)) y') →
      T.beta b ((eČ _ T.hD b).hom y') ≫
        (shiftFunctor _ (b : ℤ)).map (Q.map I₀.ι') =
      ShiftedHom.map (shiftedChainComposite hs hb g φ) Q := by
  intro s hs B J Q V A₀ q Sec B₀ J₀s a Hpl z z' g φ ψp ψ hψ hmid hg₁ hClass
  let g' := shiftedChainComposite hs hb g φ
  have hloc := coefficientShiftMap_local K E hE I₀ r s b hs hb g φ
    (A₀.iCycles s z) hg₁ (locals (I₀.cocomplex.X b)) (hlocals _)
  rw [hψ, ← shiftShortComplexMap_component hs hb ψ] at hmid
  have hmid' := congrArg (fun v => Sec.map (B₀.cochainComplexXIso (b : ℤ) b rfl).hom v) hmid
  change _ = Sec.map (B₀.cochainComplexXIso (b : ℤ) b rfl).hom
    (Sec.map (shiftShortComplexMap hs hb ψ).τ₂ (A₀.iCycles s z)) at hmid'
  have hcomp := Sec.map_comp (shiftShortComplexMap hs hb ψ).τ₂
    (B₀.cochainComplexXIso (b : ℤ) b rfl).hom
  have hmid'' := hmid'.trans (congr($hcomp (A₀.iCycles s z))).symm
  have hLocal := (congrArg (fun v => (locals (I₀.cocomplex.X b)).toLocal ⊤ v) hmid'').trans hloc
  exact hBeta q I₀ B₀ (fun j => locals (I₀.cocomplex.X j)) (eČ _ T.hD) T.beta hc
    b z' y' g' hClass hLocal

set_option maxHeartbeats 1200000 in
/-- The scheme-side comparison from the two frozen resolution and transport results. -/
theorem schemeCechComparison_conditional.{v} :
    betaFromResolutionCycleType.{v} →
    transportSectionCycleType.{v} →
    schemeCechComparisonType.{v} := by
  intro hBeta hTransport k hk Z P i p A H F S D C I L G n d K E hE J₀ hOrder U eČ hW T r b hb y
    W N J B m s Z₁ H₀ σ β t ht
  let q := i ≫ p
  let Q := DerivedCategory.Q (C := Z.Modules)
  let O := K.dualTensor E hE
  let V := homModel S B J
  let M := internalHom E W
  let δ : N ⟶ M := (O.iso W).hom
  let A₀ := (moduleSections (⊤ : Z.Opens)).obj V.obj
  have hsurj : Function.Surjective (A₀.homologyπ s) :=
    (ModuleCat.epi_iff_surjective _).1 inferInstance
  obtain ⟨z, hz⟩ := hsurj t
  obtain ⟨g, hg₁, hg₂⟩ := representative_on_top S B J s z
  obtain ⟨locals, _, hlocals, hAdd, hHom, hInj, hcanon⟩ := T.beta_canonical
  letI := hAdd
  letI := hHom
  letI := hInj
  let I₀ : InjectiveResolution W := injectiveResolution W
  let B₀ := mapResolution (internalHomFunctor E) I₀
  let I₁ : InjectiveComplex Z := ⟨I₀.cochainComplex, ⟨⟨0, inferInstance⟩, fun a => inferInstance⟩⟩
  obtain ⟨φ, hφ⟩ := liftShiftedChainMap J.obj I₁ (n : ℤ) (d : ℤ)
    (K.shifted.hom ≫ (shiftFunctor _ (d : ℤ)).map (Q.map I₀.ι'))
  let ψ := coefficientShiftMap O I₀ (K.tensorModel E hE).hom (n : ℤ) (d : ℤ) φ
  let Bp := natResolutionPlus B₀
  let ψp := liftBetweenShifts (K := V) (L := Bp) ψ
  let a := resolutionAugmentationPlus B₀
  have hφ' : mapBetweenShifts Q φ =
      K.shifted.hom ≫ (shiftFunctor _ (d : ℤ)).map (Q.map I₀.ι') := hφ
  have hσ := schemeComparison_augmented K E hE I₀ φ hφ'
  have hs : (n : ℤ) + r = s := rfl
  have hψ := mapBetweenShifts_liftBetweenShifts (K := V) (L := Bp)
    (n := (n : ℤ)) (d := (d : ℤ)) ψ
  rw [← hz] at ht
  obtain ⟨z', hmid, hClass'⟩ :=
    schemeClass_transport hTransport q D B J δ a hs hb σ.hom ψp hσ z y ht
  have hδ : δ = T.dualTensor.hom :=
    congrArg Iso.hom (dualTensor_eq_evaluationPairing q O T)
  have hClass := hClass'
  rw [hδ] at hClass
  let yβ := (baseCohomologyValue q ⊤ b).map T.dualTensor.hom y
  have hRep := beta_after_transport hBeta K E hE I₀ T locals hlocals (hcanon I₀)
    r b hb yβ z z' g φ ψp hψ hmid hg₁ hClass
  rw [← hz]
  exact compare_representative_with_beta K E I₀ r b hb z g φ hφ β hRep hg₂

end SchemeFoundations.RegularEmbeddingSchemeCechClass

universe v8_closure_b43aba8e9a0f5968_u0
theorem _root_.«SchemeFoundations».«RegularEmbeddingSchemeCechClass».«schemeCechComparison» : _root_.«Specs».«SchemeFoundations».«RegularEmbeddingSchemeCechClass».«schemeCechComparisonType».{v8_closure_b43aba8e9a0f5968_u0} :=
  @_root_.«SchemeFoundations».«RegularEmbeddingSchemeCechClass».«schemeCechComparison_conditional».{v8_closure_b43aba8e9a0f5968_u0} (@_root_.«SchemeFoundations».«RegularEmbeddingSchemeCechResolutionClass».«betaFromResolutionCycle».{v8_closure_b43aba8e9a0f5968_u0}) (@_root_.«SchemeFoundations».«RegularEmbeddingSchemeScalarTransport».«transportSectionCycle».{v8_closure_b43aba8e9a0f5968_u0})
