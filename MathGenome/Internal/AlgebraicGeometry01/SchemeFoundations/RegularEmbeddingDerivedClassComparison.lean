import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.RegularEmbeddingDerivedClassComparison
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.RegularEmbeddingAmbientClassTransport
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.RegularEmbeddingSchemeCechClass
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FiniteLocallyFreeDualTensor
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ClosedPushforwardTraceSections
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RegularEmbeddingAmbientClassTransport
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RegularEmbeddingSchemeCechClass
noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Functor CategoryTheory.Limits Opposite
open scoped AlgebraicGeometry

universe u

namespace SchemeFoundations.RegularEmbeddingDerivedClassComparison

open Specs.SchemeFoundations.RegularEmbeddingDerivedClassComparison
open Specs.SchemeFoundations.DerivedSheafHom
open Specs.SchemeFoundations.RegularEmbeddingAmbientClassTransport
  (ambientTransportType homAdjunctionOnPlus homAdjunctionOnSections shiftedAugmentation
    unshiftAmbientClass)
open Specs.SchemeFoundations.RegularEmbeddingSchemeCechClass
  (schemeCechComparisonType schemeComparison schemeClass)
open Specs.SchemeFoundations.ClosedPushforwardTraceSections
open Specs.SchemeFoundations.CechDerivedUnitEvaluation (HScalar)

open Specs.SchemeFoundations.RegularEmbeddingDualizingSheaf
open SchemeFoundations.LineBundleSpecs
open SchemeFoundations.FiniteLocallyFreeDualTensorSpecs
open SchemeFoundations.FiniteLocallyFreeDualTensor (mapInternalHom_section dualTensorHom
  dualTensorHom_isComparison dualTensorHom_natural)
open private homPresheafIso from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
open private shiftedCoefficientIso from MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.RegularEmbeddingSchemeCechClass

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

private theorem internalMap_comp (H : InternalMaps.{u}) {X : Scheme.{u}}
    {E₀ E₁ E₂ W₀ W₁ W₂ : X.Modules}
    (f : E₁ ⟶ E₀) (g : E₂ ⟶ E₁) (v : W₀ ⟶ W₁) (w : W₁ ⟶ W₂) :
    H.map f v ≫ H.map g w = H.map (g ≫ f) (v ≫ w) := by
  simp only [internalMap_eq]
  ext U x
  obtain ⟨a, rfl⟩ := homToSheaf_surjective E₀ W₀ U x
  change (mapInternalHom g w).app U ((mapInternalHom f v).app U
    ((homToSheaf E₀ W₀).app (op U) a)) = _
  rw [mapInternalHom_section, mapInternalHom_section, mapInternalHom_section]
  congr 1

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

private def coefficientPrecomp {E E' : Z.Modules} (O : DualTensor H E) (O' : DualTensor H E')
    (f : E ⟶ E') : O'.homFunctor ⟶ O.homFunctor where
  app N := (O'.objIso N).hom ≫ H.map f (𝟙 N) ≫ (O.objIso N).inv
  naturality N N' g := by
    apply (cancel_mono (O.objIso N').hom).mp
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, O.homMap, Iso.inv_hom_id_assoc]
    rw [← Category.assoc, O'.homMap, Category.assoc]
    simp only [internalMap_comp, Category.id_comp, Category.comp_id]

private theorem coefficientPrecomp_app {E E' : Z.Modules} (O : DualTensor H E)
    (O' : DualTensor H E') (f : E ⟶ E') (N : Z.Modules) :
    (coefficientPrecomp O O' f).app N ≫ ((O.objIso N) ≪≫ (O.iso N).symm).hom =
      ((O'.objIso N) ≪≫ (O'.iso N).symm).hom ≫ dualCoefficientMap (W := N) f := by
  have h₁ := dualTensor_unique (O.evaluates N) (dualTensorHom_isComparison E N)
  have h₂ := dualTensor_unique (O'.evaluates N) (dualTensorHom_isComparison E' N)
  simp only [coefficientPrecomp, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Iso.inv_hom_id_assoc]
  rw [← cancel_mono (O.iso N).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [h₁, dualCoefficientMap, dualTensorHom_natural, ← h₂, Iso.inv_hom_id_assoc, internalMap_eq]

@[reassoc]
private theorem totalMap_projection {X : Scheme.{u}} {B B' J J' : Complex X}
    (f : B' ⟶ B) (g : J ⟶ J') (r : ℤ) (t : CochainComplex.HomComplex.Triplet r) :
    (totalMap S f g).f r ≫ (S.degreeIso B' J' r).hom ≫ Pi.π _ t =
      (S.degreeIso B J r).hom ≫ Pi.π _ t ≫ H.map (f.f t.p) (g.f t.q) :=
  S.map_degree f g r t

private theorem closedHomComplex_natural (G : HomAdjunction F C L)
    {B B' : BoundedComplex Z} (f : B ⟶ B') :
    totalMap S ((pushComplex i).map f.hom) (𝟙 I.obj) ≫ (G.complexIso B).hom =
      (G.complexIso B').hom ≫ (pushComplex i).map
        (totalMap S f.hom (𝟙 (asInjective L).obj)) := by
  apply HomologicalComplex.hom_ext
  intro r
  let e := S.degreeIso B.obj (asInjective L).obj r
  apply (cancel_mono ((push i).map e.hom)).mp
  apply (isLimitOfPreserves (push i) (productIsProduct _)).hom_ext
  rintro ⟨t⟩
  let π (B₀ : BoundedComplex Z) := (S.degreeIso B₀.obj (asInjective L).obj r).hom ≫ Pi.π _ t
  simp only [Functor.mapCone_π_app, Fan.mk_π_app,
    HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f]
  change ((totalMap S ((pushComplex i).map f.hom) (𝟙 I.obj)).f r ≫
      (G.complexIso B).hom.f r) ≫ (push i).map (π B) =
    ((G.complexIso B').hom.f r ≫ (push i).map
      ((totalMap S f.hom (𝟙 (asInjective L).obj)).f r)) ≫ (push i).map (π B)
  simp only [Category.assoc]
  rw [← Functor.map_comp]
  have hproj : (totalMap S f.hom (𝟙 (asInjective L).obj)).f r ≫ π B =
        π B' ≫ H.map (f.hom.f t.p) (𝟙 ((asInjective L).obj.X t.q)) :=
    (totalMap_projection f.hom (𝟙 (asInjective L).obj) r t).trans (by simp only [HomologicalComplex.id_f, π, Category.assoc])
  rw [hproj, Functor.map_comp]
  change (totalMap S ((pushComplex i).map f.hom) (𝟙 I.obj)).f r ≫
      ((G.complexIso B).hom.f r ≫ (push i).map (π B)) =
    (G.complexIso B').hom.f r ≫ (push i).map (π B') ≫
      (push i).map (H.map (f.hom.f t.p) (𝟙 ((asInjective L).obj.X t.q)))
  have hB : (G.complexIso B).hom.f r ≫ (push i).map (π B) = _ := G.component B r t
  have hB' : (G.complexIso B').hom.f r ≫ (push i).map (π B') = _ := G.component B' r t
  rw [hB, reassoc_of% hB']
  simp only [totalMap_projection_assoc, HomologicalComplex.id_f,
    Functor.mapHomologicalComplex_map_f]
  have h := F.naturality (f.hom.f t.p) (𝟙 (I.obj.X t.q))
  have hR : A.right.map (𝟙 (I.obj.X t.q)) = 𝟙 ((asInjective L).obj.X t.q) := A.right.map_id _
  rw [hR] at h
  rw [← h]

private theorem tensorModel_natural {k : Type u} [Field k] {p : P ⟶ Spec (CommRingCat.of k)}
    {n d : ℕ} (K : DualizingComparison (p := p) F G n d)
    {E E' : Z.Modules} (hE : IsFiniteLocallyFree E) (hE' : IsFiniteLocallyFree E')
    (f : E ⟶ E') :
    let O := K.dualTensor E hE
    let O' := K.dualTensor E' hE'
    letI := O.additive
    letI := O'.additive
    totalMap S ((HomologicalComplex.single Z.Modules (.up ℤ) 0).map f)
        (𝟙 (asInjective L).obj) ≫ (K.tensorModel E hE).hom =
      (K.tensorModel E' hE').hom ≫
        ((coefficientPrecomp O O' f).mapHomologicalComplex (.up ℤ)).app (asInjective L).obj := by
  dsimp only
  apply HomologicalComplex.hom_ext
  intro r
  apply (cancel_mono (((K.dualTensor E hE).objIso ((asInjective L).obj.X r)).hom)).mp
  let KZ := (asInjective L).obj
  let O := K.dualTensor E hE
  let O' := K.dualTensor E' hE'
  let f₀ := (HomologicalComplex.single Z.Modules (.up ℤ) 0).map f
  change ((totalMap S f₀ (𝟙 KZ)).f r ≫ (K.tensorModel E hE).hom.f r) ≫ (O.objIso (KZ.X r)).hom =
    ((K.tensorModel E' hE').hom.f r ≫ (coefficientPrecomp O O' f).app (KZ.X r)) ≫ (O.objIso (KZ.X r)).hom
  rw [Category.assoc, K.tensorModel_component]
  simp only [Category.assoc, coefficientPrecomp, Iso.inv_hom_id, Category.comp_id]
  have h' : (K.tensorModel E' hE').hom.f r ≫ (O'.objIso (KZ.X r)).hom = _ :=
    K.tensorModel_component E' hE' r
  rw [reassoc_of% h']
  rw [totalMap_projection_assoc, HomologicalComplex.id_f]
  simp only [internalMap_comp]
  have h : (HomologicalComplex.singleObjXSelf (.up ℤ) 0 E).inv ≫ f₀.f 0 =
      f ≫ (HomologicalComplex.singleObjXSelf (.up ℤ) 0 E').inv :=
    ((HomologicalComplex.singleCompEvalIsoSelf Z.Modules (c := .up ℤ) 0).inv.naturality f).symm
  rw [h]

private theorem shiftedCoefficientIso_natural {J : DC Z} {W : Z.Modules} {n d : ℕ}
    (s : J⟦(n : ℤ)⟧ ≅ ((single Z).obj W)⟦(d : ℤ)⟧)
    {E E' : Z.Modules} (O : DualTensor H E) (O' : DualTensor H E') (f : E ⟶ E') :
    letI := O.additive
    letI := O.exactLimits
    letI := O.exactColimits
    letI := O'.additive
    letI := O'.exactLimits
    letI := O'.exactColimits
    CommSq ((shiftFunctor _ (n : ℤ)).map ((coefficientPrecomp O O' f).mapDerivedCategory.app J))
      (shiftedCoefficientIso s O').hom (shiftedCoefficientIso s O).hom
      ((shiftFunctor _ (d : ℤ)).map ((single Z).map (dualCoefficientMap (W := W) f))) := by
  letI := O.additive
  letI := O.exactLimits
  letI := O.exactColimits
  letI := O'.additive
  letI := O'.exactLimits
  letI := O'.exactColimits
  let τ := (coefficientPrecomp O O' f).mapDerivedCategory
  let e := O.homFunctor.mapDerivedCategorySingleFunctor 0
  let e' := O'.homFunctor.mapDerivedCategorySingleFunctor 0
  have h₁ := (show CommSq (τ.app (J⟦(n : ℤ)⟧))
        (((O'.homFunctor.mapDerivedCategory.commShiftIso (n : ℤ)).app J).hom)
        (((O.homFunctor.mapDerivedCategory.commShiftIso (n : ℤ)).app J).hom)
        ((shiftFunctor _ (n : ℤ)).map (τ.app J)) from
      ⟨(NatTrans.shift_app_comm τ (n : ℤ) J).symm⟩).vert_inv
  have h₂ : CommSq (τ.app (J⟦(n : ℤ)⟧))
        (O'.homFunctor.mapDerivedCategory.map s.hom)
        (O.homFunctor.mapDerivedCategory.map s.hom)
        (τ.app (((single Z).obj W)⟦(d : ℤ)⟧)) :=
    ⟨(τ.naturality s.hom).symm⟩
  have h₃ : CommSq (τ.app (((single Z).obj W)⟦(d : ℤ)⟧))
        ((O'.homFunctor.mapDerivedCategory.commShiftIso (d : ℤ)).hom.app ((single Z).obj W))
        ((O.homFunctor.mapDerivedCategory.commShiftIso (d : ℤ)).hom.app ((single Z).obj W))
        ((shiftFunctor _ (d : ℤ)).map (τ.app ((single Z).obj W))) :=
    ⟨(NatTrans.shift_app_comm τ (d : ℤ) ((single Z).obj W)).symm⟩
  have h₄ : CommSq (τ.app ((single Z).obj W)) (e'.hom.app W) (e.hom.app W)
      ((single Z).map ((coefficientPrecomp O O' f).app W)) := by
    constructor
    rw [NatTrans.mapDerivedCategory_app_singleFunctor_obj]
    simp [e, e', Category.assoc]
  have h₅ : CommSq ((coefficientPrecomp O O' f).app W)
      ((O'.objIso W) ≪≫ (O'.iso W).symm).hom
      ((O.objIso W) ≪≫ (O.iso W).symm).hom
      (dualCoefficientMap (W := W) f) :=
    ⟨coefficientPrecomp_app O O' f W⟩
  have h := h₁.vert_comp (h₂.vert_comp (h₃.vert_comp
    ((shiftFunctor _ (d : ℤ)).map_commSq (h₄.vert_comp ((single Z).map_commSq h₅)))))
  simpa only [shiftedCoefficientIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    Iso.app_hom, Iso.app_inv, Iso.symm_hom, Functor.map_comp, Category.assoc] using h

set_option maxHeartbeats 1000000 in
/-- The regular comparison is contravariantly natural on finite locally free sources. -/
theorem comparisonNaturality_conditional : comparisonNaturalityType.{u} := by
  intro k hk Z P i p A H F S D C I L G n d K E E' hE hE' f
  let W := ωZ i p d
  let J := (asInjective L).obj
  let B := (singleBounded Z 0).obj E
  let B' := (singleBounded Z 0).obj E'
  let g : B ⟶ B' := (singleBounded Z 0).map f
  let m : pushBounded i B ⟶ pushBounded i B' := (bounded P).homMk ((pushComplex i).map g.hom)
  let O := K.dualTensor E hE
  let O' := K.dualTensor E' hE'
  letI := O.additive
  letI := O.exactLimits
  letI := O.exactColimits
  letI := O'.additive
  letI := O'.exactLimits
  letI := O'.exactColimits
  letI := A.exactPush
  let τ := coefficientPrecomp O O' f
  let τD := τ.mapDerivedCategory
  let Q := DerivedCategory.Q (C := P.Modules)
  let v := ((boundedQ P).map m).op
  let M := (injectiveQ P).obj I
  let a := (D.rHom P).map (X := (op (pushedSource i E'), M))
    (Y := (op (pushedSource i E), M)) (v, 𝟙 M)
  let t := totalMap S ((pushComplex i).map g.hom) (𝟙 I.obj)
  let tZ := totalMap S g.hom (𝟙 J)
  let uZ := (τ.mapHomologicalComplex (.up ℤ)).app J
  let T := pushDerived A
  let eq₁ (B₀ : BoundedComplex Z) :=
    DerivedCategory.Plus.ι.mapIso ((D.model P).app (op (pushBounded i B₀), I)) ≪≫
    (DerivedCategory.Plus.QCompιIso P.Modules).app (homModel S (pushBounded i B₀) I)
  have h₁ : CommSq (DerivedCategory.Plus.ι.map a) (eq₁ B').hom (eq₁ B).hom (Q.map t) := by
    let z : (op (pushBounded i B'), I) ⟶ (op (pushBounded i B), I) := (m.op, 𝟙 I)
    have h : a ≫ (D.model P).hom.app (op (pushBounded i B), I) =
        (D.model P).hom.app (op (pushBounded i B'), I) ≫
          DerivedCategory.Plus.Q.map ((modelPlus S P).map z) := by
      have hz : (((boundedQ P).op.prod (injectiveQ P)) ⋙ D.rHom P).map z = a := by
        change (D.rHom P).map (X := (op (pushedSource i E'), M))
          (Y := (op (pushedSource i E), M)) (v, (injectiveQ P).map (𝟙 I)) = _
        rw [CategoryTheory.Functor.map_id]
      have h₀ := (D.model P).hom.naturality z
      change (D.rHom P).map (((boundedQ P).op.prod (injectiveQ P)).map z) ≫ _ = _ at h₀
      change (((boundedQ P).op.prod (injectiveQ P)) ⋙ D.rHom P).map z ≫ _ = _ at h₀
      rwa [hz] at h₀
    have h' : DerivedCategory.Plus.ι.map (DerivedCategory.Plus.Q.map ((modelPlus S P).map z)) ≫
        (DerivedCategory.Plus.QCompιIso P.Modules).hom.app (homModel S (pushBounded i B) I) =
      (DerivedCategory.Plus.QCompιIso P.Modules).hom.app (homModel S (pushBounded i B') I) ≫
        Q.map t := (DerivedCategory.Plus.QCompιIso P.Modules).hom.naturality ((modelPlus S P).map z)
    exact ⟨by simp only [eq₁, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Category.assoc]
              rw [← Functor.map_comp_assoc, h, Functor.map_comp, Category.assoc, h']⟩

  have h₂₀ : CommSq t (G.complexIso B').hom (G.complexIso B).hom ((pushComplex i).map tZ) :=
    ⟨closedHomComplex_natural G g⟩
  have h₂₁ : CommSq tZ (K.tensorModel E' hE').hom (K.tensorModel E hE).hom uZ :=
    ⟨tensorModel_natural K hE hE' f⟩
  have h₂ := Q.map_commSq (h₂₀.vert_comp ((pushComplex i).map_commSq h₂₁))
  let e₀ := (push i).mapDerivedCategoryFactors
  have h₃₀ : CommSq (Q.map ((pushComplex i).map uZ))
      (e₀.inv.app _) (e₀.inv.app _) (T.map (DerivedCategory.Q.map uZ)) :=
    ⟨e₀.inv.naturality uZ⟩
  let e₃ := O.homFunctor.mapDerivedCategoryFactors
  let e₃' := O'.homFunctor.mapDerivedCategoryFactors
  have h₃₁ : CommSq (DerivedCategory.Q.map uZ)
      (e₃'.inv.app J) (e₃.inv.app J) (τD.app (DerivedCategory.Q.obj J)) := by
    constructor
    rw [NatTrans.mapDerivedCategory_app_Q_obj]
    simp [e₃', e₃, uZ]
  have h₃ := h₃₀.vert_comp (T.map_commSq h₃₁)
  let Tn := T.commShiftIso (n : ℤ)
  let Td := T.commShiftIso (d : ℤ)
  have h₄ : CommSq ((shiftFunctor _ (n : ℤ)).map (T.map (τD.app (DerivedCategory.Q.obj J))))
      (Tn.inv.app _) (Tn.inv.app _) (T.map ((shiftFunctor _ (n : ℤ)).map (τD.app (DerivedCategory.Q.obj J)))) :=
    ⟨Tn.inv.naturality _⟩
  have h₅ := T.map_commSq (shiftedCoefficientIso_natural K.shifted O O' f)
  have h₆₀ : CommSq (T.map ((shiftFunctor _ (d : ℤ)).map
        ((single Z).map (dualCoefficientMap (W := W) f))))
      (Td.hom.app _) (Td.hom.app _)
      ((shiftFunctor _ (d : ℤ)).map (T.map ((single Z).map (dualCoefficientMap (W := W) f)))) :=
    ⟨Td.hom.naturality _⟩
  have h₆₁ : CommSq (T.map ((single Z).map (dualCoefficientMap (W := W) f)))
      (viaPushSingle A _).hom (viaPushSingle A _).hom
      ((single P).map ((push i).map (dualCoefficientMap (W := W) f))) :=
    ⟨((push i).mapDerivedCategorySingleFunctor 0).hom.naturality _⟩
  have h := ((shiftFunctor _ (n : ℤ)).map_commSq
    (h₁.vert_comp (h₂.vert_comp h₃))).vert_comp
      (h₄.vert_comp (h₅.vert_comp (h₆₀.vert_comp ((shiftFunctor _ (d : ℤ)).map_commSq h₆₁))))
  rw [K.compare_eq E hE, K.compare_eq E' hE']
  have hw := h.w
  simp only [eq₁, shiftedCoefficientIso, Iso.app_hom, Iso.app_inv, Iso.trans_hom,
    Iso.symm_hom, Functor.mapIso_hom, Functor.map_comp, Category.assoc] at hw ⊢
  exact hw

/-- Shift normalization for the base-linear comparison on the terminal open. -/
theorem unshiftAmbientClass_comparison {k : Type u} [Field k]
    (p : P ⟶ Spec (CommRingCat.of k)) (C : SectionsComparison D)
    (B : DerivedCategory.Bounded P.Modules) {V M : DerivedCategory.Plus P.Modules}
    (s r : ℤ) (e : V ≅ M⟦s⟧)
    (x : (baseHypercohomology p ⊤ r).obj ((D.rHom P).obj (op B, V))) :
    let T := onOpenDerived (⊤ : P.Opens)
    let j := DerivedCategory.Plus.ι (C := P.Modules)
    let e' := T.map (j.map e.hom) ≫ T.map ((j.commShiftIso s).hom.app M) ≫
      (T.commShiftIso s).hom.app (j.obj M)
    C.comparison ⊤ B M (s + r) (unshiftAmbientClass p C B s r e x) =
      baseComparison C p ⊤ B V r x ≫ (shiftFunctor _ r).map e' ≫
        (shiftFunctorAdd _ s r).inv.app (T.obj (j.obj M)) := by
  let T := homInSecond D B
  letI : T.CommShift ℤ := D.secondShift B
  let y : (hypercohomology ⊤ r).obj (T.obj V) := (C.baseIso p ⊤ r).hom.app (T.obj V) x
  let j := DerivedCategory.Plus.ι (C := P.Modules)
  let Q := onOpenDerived (⊤ : P.Opens)
  have he := C.naturality ⊤ (𝟙 B) e.hom r y
  have he' :
      C.comparison ⊤ B (M⟦s⟧) r ((hypercohomology ⊤ r).map (T.map e.hom) y) =
      C.comparison ⊤ B V r y ≫ (shiftFunctor _ r).map (Q.map (j.map e.hom)) := by
    simp only [CategoryTheory.Functor.map_id, Category.id_comp] at he
    exact he
  have hx : C.comparison ⊤ B V r y = baseComparison C p ⊤ B V r x := rfl
  dsimp only [unshiftAmbientClass]
  rw [Functor.map_comp]
  change C.comparison ⊤ B M (s + r) ((hypercohomologyShift ⊤ (T.obj M) s r).hom
    ((hypercohomology ⊤ r).map ((T.commShiftIso s).hom.app M)
      ((hypercohomology ⊤ r).map (T.map e.hom) y))) = _
  refine (C.shiftSecond ⊤ B M s r ((hypercohomology ⊤ r).map (T.map e.hom) y)).trans ?_
  rw [he', hx]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Functor.map_comp, Category.assoc]
  rfl

/-- The shifted ambient class is equivalent to its class in the unshifted
injective model, with the same adjoint morphism on either side. -/
theorem unshiftAmbientClass_iff {k : Type u} [Field k]
    (p : P ⟶ Spec (CommRingCat.of k)) (C : SectionsComparison D)
    (B : DerivedCategory.Bounded P.Modules) {V M : DerivedCategory.Plus P.Modules}
    (s r : ℤ) (e : V ≅ M⟦s⟧)
    (x : (baseHypercohomology p ⊤ r).obj ((D.rHom P).obj (op B, V)))
    (c : DerivedCategory.Bounded.ι.obj B ⟶ (DerivedCategory.Plus.ι.obj M)⟦s + r⟧) :
    let j := DerivedCategory.Plus.ι (C := P.Modules)
    let a := j.mapIso e ≪≫ (j.commShiftIso s).app M
    let f := c ≫ (shiftFunctorAdd _ s r).hom.app (j.obj M) ≫ (shiftFunctor _ r).map a.inv
    C.comparison ⊤ B M (s + r) (unshiftAmbientClass p C B s r e x) =
      restrictMorph ⊤ (s + r) c ↔
    baseComparison C p ⊤ B V r x = restrictMorph ⊤ r f := by
  let j := DerivedCategory.Plus.ι (C := P.Modules)
  let Q := onOpenDerived (⊤ : P.Opens)
  let a := j.mapIso e ≪≫ (j.commShiftIso s).app M
  let f : ShiftedHom (DerivedCategory.Bounded.ι.obj B) (j.obj V) r :=
    c ≫ (shiftFunctorAdd _ s r).hom.app (j.obj M) ≫ (shiftFunctor _ r).map a.inv
  let A₁ : ShiftedHom (j.obj V) (j.obj M) s := a.hom
  have hf : f.comp A₁ rfl = c := by
    dsimp only [f, A₁, ShiftedHom.comp]
    simp only [shiftFunctorAdd'_eq_shiftFunctorAdd, Category.assoc, ← Functor.map_comp_assoc,
      Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp, Iso.hom_inv_id_app,
      ]
    rw [Category.comp_id]
  have hm := ShiftedHom.map_comp f A₁ rfl Q
  rw [hf] at hm
  let b := Q.mapIso a ≪≫ (Q.commShiftIso s).app (j.obj M)
  let q := (shiftFunctor _ r).map b.hom ≫ (shiftFunctorAdd _ s r).inv.app (Q.obj (j.obj M))
  have hmr : restrictMorph ⊤ (s + r) c = (restrictMorph ⊤ r f) ≫ q := by
    simp only [ShiftedHom.comp, ShiftedHom.map, restrictMorph, shiftFunctorAdd'_eq_shiftFunctorAdd,
      q, b, Functor.mapIso_hom, Iso.trans_hom, Iso.app_hom, Category.assoc] at hm ⊢
    exact hm
  let h := unshiftAmbientClass_comparison p C B s r e x
  have hr : C.comparison ⊤ B M (s + r) (unshiftAmbientClass p C B s r e x) =
      baseComparison C p ⊤ B V r x ≫ q := by
    simp only [q, b, a, Functor.mapIso_hom, Iso.trans_hom, Functor.map_comp, Iso.app_hom,
      Category.assoc] at h ⊢
    exact h
  change _ ↔ baseComparison C p ⊤ B V r x = restrictMorph ⊤ r f
  haveI : IsIso q := by dsimp only [q]; infer_instance
  rw [hr, hmr, cancel_mono]

theorem adjunctionClass_iff (G : HomAdjunction F C L) (B : BoundedComplex Z) (r : ℤ)
    (f : (pushDerived A).obj (DerivedCategory.Q.obj B.obj) ⟶ (DerivedCategory.Q.obj I.obj)⟦r⟧)
    (x : (hypercohomology (⊤ : P.Opens) r).obj (rHomModel D (pushBounded i B) I)) :
    letI := A.exactPush
    let eB := (push i).mapDerivedCategoryFactors.app B.obj
    let eI := injectiveQIso I
    let J := asInjective L
    let eJ := injectiveQIso J
    C.comparison ⊤ ((boundedQ P).obj (pushBounded i B)) ((injectiveQ P).obj I) r x =
      restrictMorph ⊤ r (eB.inv ≫ f ≫ (shiftFunctor _ r).map eI.inv) ↔
    C.comparison ⊤ ((boundedQ Z).obj B) ((injectiveQ Z).obj J) r ((G.hyperIso B r).hom x) =
      restrictMorph ⊤ r (L.homEquiv _ r f ≫ (shiftFunctor _ r).map eJ.inv) := by
  letI := A.exactPush
  let eB := (push i).mapDerivedCategoryFactors.app B.obj
  let eI := injectiveQIso I
  let cP := C.comparison ⊤ ((boundedQ P).obj (pushBounded i B)) ((injectiveQ P).obj I) r
  let cZ := C.comparison ⊤ ((boundedQ Z).obj B) ((injectiveQ Z).obj (asInjective L)) r
  let g := restrictMorph ⊤ r (eB.inv ≫ f ≫ (shiftFunctor _ r).map eI.inv)
  let y := cP.symm g
  have hy := cP.apply_symm_apply g
  have hGy := G.compares B r f y hy
  refine ⟨G.compares B r f x, fun hx ↦ ?_⟩
  have hxy : x = y := by
    apply (ConcreteCategory.bijective_of_isIso (G.hyperIso B r).hom).injective
    apply cZ.injective
    exact hx.trans hGy.symm
  exact (congrArg cP hxy).trans hy

/-- The projective class condition reduces to the unshifted scheme-side
injective comparison by the actual annihilator adjunction. -/
theorem projectiveAdjoint_class_iff {k : Type u} [Field k] {p : P ⟶ Spec (CommRingCat.of k)}
    {n d : ℕ} (K : DualizingComparison (p := p) F G n d)
    (ρ : (single P).obj (ωP p n) ≅ DerivedCategory.Q.obj I.obj)
    (E : Z.Modules) (r : ℤ)
    (b : (single Z).obj E ⟶ (((single Z).obj (ωZ i p d))⟦(d : ℤ)⟧)⟦r⟧)
    (x : (baseHypercohomology p ⊤ r).obj ((D.rHom P).obj
      (op (pushedSource i E), (stalk P).obj (ωP p n)⟦(n : ℤ)⟧))) :
    let B := (singleBounded Z 0).obj E
    let V := (stalk P).obj (ωP p n)⟦(n : ℤ)⟧
    let J := asInjective L
    let s := (n : ℤ) + r
    let y := unshiftAmbientClass p C (pushedSource i E) (n : ℤ) r (shiftedAugmentation ρ) x
    let z := (G.hyperIso B s).hom y
    let b₀ := b ≫ (shiftFunctor _ r).map K.shifted.inv ≫ (shiftFunctorAdd _ (n : ℤ) r).inv.app _
    baseComparison C p ⊤ (pushedSource i E) V r x = restrictMorph ⊤ r
      (projectiveAdjoint K ρ E r b) ↔
    C.comparison ⊤ ((boundedQ Z).obj B) ((injectiveQ Z).obj J) s z =
      restrictMorph ⊤ s (b₀ ≫ (shiftFunctor _ s).map (injectiveQIso J).inv) := by
  letI := A.exactPush
  let B := (singleBounded Z 0).obj E
  let eB := (push i).mapDerivedCategoryFactors.app B.obj
  let j := DerivedCategory.Plus.ι (C := P.Modules)
  let M := (injectiveQ P).obj I
  let N := (stalk P).obj (ωP p n)
  let eI := injectiveQIso I
  let ρ' : N ≅ M := j.preimageIso (ρ ≪≫ eI.symm)
  let V := N⟦(n : ℤ)⟧
  let s := (n : ℤ) + r
  let e := shiftedAugmentation ρ
  let J := asInjective L
  let b₀ := b ≫ (shiftFunctor _ r).map K.shifted.inv ≫ (shiftFunctorAdd _ (n : ℤ) r).inv.app _
  let f := (L.homEquiv (DerivedCategory.Q.obj B.obj) s).symm b₀
  let c := eB.inv ≫ f ≫ (shiftFunctor _ s).map eI.inv
  let a := j.mapIso e ≪≫ (j.commShiftIso (n : ℤ)).app M
  have ha : a.inv = (shiftFunctor _ (n : ℤ)).map (eI.hom ≫ ρ.inv) ≫
      (j.commShiftIso (n : ℤ)).inv.app N := by
    have hn := j.commShiftIso_inv_naturality ρ'.inv (n : ℤ)
    change (j.commShiftIso (n : ℤ)).inv.app M ≫ j.map ((shiftFunctor _ (n : ℤ)).map ρ'.inv) = _
    rw [← hn]
    have hρ : j.map ρ'.inv = eI.hom ≫ ρ.inv := by
      change j.map (j.preimage _) = _
      rw [Functor.map_preimage]
      rfl
    rw [hρ]
  have hc : c ≫ (shiftFunctorAdd _ (n : ℤ) r).hom.app (j.obj M) ≫ (shiftFunctor _ r).map a.inv =
      projectiveAdjoint K ρ E r b := by
    rw [ha]
    unfold projectiveAdjoint
    simp only [c, Functor.map_comp, Category.assoc]
    have h : (shiftFunctor _ s).map eI.inv ≫
        (shiftFunctorAdd _ (n : ℤ) r).hom.app (j.obj M) =
      (shiftFunctorAdd _ (n : ℤ) r).hom.app (DerivedCategory.Q.obj I.obj) ≫
        (shiftFunctor _ r).map ((shiftFunctor _ (n : ℤ)).map eI.inv) :=
      (shiftFunctorAdd _ (n : ℤ) r).hom.naturality eI.inv
    rw [reassoc_of% h]
    simp only [← Functor.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]
    rfl
  have h₁ := unshiftAmbientClass_iff p C (pushedSource i E) (n : ℤ) r e x c
  change _ ↔ baseComparison C p ⊤ (pushedSource i E) V r x =
    restrictMorph ⊤ r (c ≫ (shiftFunctorAdd _ (n : ℤ) r).hom.app (j.obj M) ≫ (shiftFunctor _ r).map a.inv) at h₁
  rw [hc] at h₁
  have h₂ := adjunctionClass_iff G B s f
    (unshiftAmbientClass p C (pushedSource i E) (n : ℤ) r e x)
  rw [AddEquiv.apply_symm_apply] at h₂
  exact h₁.symm.trans h₂

section RegularComparisonFactors

open Specs.SchemeFoundations.ClosedPushforwardTraceSections (exactPush exactPushStalkValue)

variable {Z P : Scheme.{u}} {i : Z ⟶ P} {k : Type u} [Field k]
variable {p : P ⟶ Spec (CommRingCat.of k)}
variable {A : ClosedAdjunction i} {H : InternalMaps.{u}} {F : ClosedHom A H}
variable {S : SignedModel H} {D : DerivedModel H S} {C : SectionsComparison D}
variable {I : InjectiveComplex P} {L : InjectiveAdjunction A I} {G : HomAdjunction F C L}
variable {n d : ℕ}

theorem homAdjunctionOnPlus_map (G : HomAdjunction F C L) (B : BoundedComplex Z) :
    letI := A.exactPush
    let j := DerivedCategory.Plus.ι (C := P.Modules)
    let l := DerivedCategory.Plus.ι (C := Z.Modules)
    let U := homModel S (pushBounded i B) I
    let V := homModel S B (asInjective L)
    j.map (homAdjunctionOnPlus G B).hom =
      j.map ((D.model P).hom.app (op (pushBounded i B), I)) ≫
        (DerivedCategory.Plus.QCompιIso P.Modules).hom.app U ≫
        DerivedCategory.Q.map (G.complexIso B).hom ≫
        (push i).mapDerivedCategoryFactors.inv.app V.obj ≫
        (pushDerived A).map ((DerivedCategory.Plus.QCompιIso Z.Modules).inv.app V ≫
          l.map ((D.model Z).inv.app (op B, asInjective L))) := by
  letI := A.exactPush
  let U := homModel S (pushBounded i B) I
  let V := homModel S B (asInjective L)
  let Q := DerivedCategory.Q (C := P.Modules)
  let q := DerivedCategory.Plus.Q (C := P.Modules)
  let j := DerivedCategory.Plus.ι (C := P.Modules)
  let l := DerivedCategory.Plus.ι (C := Z.Modules)
  let a : U ≅ (push i).mapCochainComplexPlus.obj V :=
    (CochainComplex.Plus.ι P.Modules).preimageIso (G.complexIso B)
  let T := exactPush i
  let DP := pushDerived A
  have hq := (DerivedCategory.Plus.QCompιIso P.Modules).hom.naturality a.hom
  have ha : (CochainComplex.Plus.ι P.Modules).map a.hom = (G.complexIso B).hom :=
    (CochainComplex.Plus.ι P.Modules).map_preimage _
  have hp : j.map ((pushModelIso i V).inv) =
      (DerivedCategory.Plus.QCompιIso P.Modules).hom.app ((push i).mapCochainComplexPlus.obj V) ≫
      (push i).mapDerivedCategoryFactors.inv.app V.obj ≫
      DP.map ((DerivedCategory.Plus.QCompιIso Z.Modules).inv.app V) := by
    change j.map (j.preimage _) = _
    rw [Functor.map_preimage]
    change (push i).mapDerivedCategoryFactors.inv.app V.obj =
      𝟙 _ ≫ (push i).mapDerivedCategoryFactors.inv.app V.obj ≫ DP.map (𝟙 _)
    rw [Category.id_comp, DP.map_id]
    exact (Category.comp_id _).symm
  change j.map ((D.model P).hom.app (op (pushBounded i B), I) ≫ q.map a.hom ≫
    (pushModelIso i V).inv ≫ T.map ((D.model Z).inv.app (op B, asInjective L))) = _
  simp only [Functor.map_comp, Category.assoc, hp]
  rw [reassoc_of% hq]
  change _ ≫ _ ≫ Q.map ((CochainComplex.Plus.ι _).map a.hom) ≫ _ = _
  rw [ha]
  rfl


set_option maxHeartbeats 1600000 in
/-- The pushed scheme comparison is the actual regular comparison, with the
same termwise adjunction and exact functor factors. -/
theorem compare_factors_through_scheme (K : DualizingComparison (p := p) F G n d)
    (E : Z.Modules) (hE : IsFiniteLocallyFree E) :
    letI := A.exactPush
    let B := (singleBounded Z 0).obj E
    let j := DerivedCategory.Plus.ι (C := P.Modules)
    let T := exactPush i
    let m := rHomModel D B (asInjective L)
    let M := rHomModel D (pushBounded i B) I
    let N := tensor (dual E) (ωZ i p d)
    let z := (stalk Z).obj N
    let zP := (stalk P).obj ((push i).obj N)
    let b : m⟦(n : ℤ)⟧ ≅ z⟦(d : ℤ)⟧ := schemeComparison K E hE
    let e : M⟦(n : ℤ)⟧ ≅ zP⟦(d : ℤ)⟧ :=
      (shiftFunctor _ (n : ℤ)).mapIso (homAdjunctionOnPlus G B) ≪≫
      (T.commShiftIso (n : ℤ)).symm.app m ≪≫ T.mapIso b ≪≫
      (T.commShiftIso (d : ℤ)).app z ≪≫
      (shiftFunctor _ (d : ℤ)).mapIso ((exactPushStalkValue i).app N)
    K.compare E hE = (j.commShiftIso (n : ℤ)).symm.app M ≪≫
      j.mapIso e ≪≫ (j.commShiftIso (d : ℤ)).app zP := by
  letI := A.exactPush
  let B := (singleBounded Z 0).obj E
  let J := asInjective L
  let T := exactPush i
  let j := DerivedCategory.Plus.ι (C := P.Modules)
  let l := DerivedCategory.Plus.ι (C := Z.Modules)
  let DP := pushDerived A
  let m := rHomModel D B J
  let M := rHomModel D (pushBounded i B) I
  let N := tensor (dual E) (ωZ i p d)
  let z := (stalk Z).obj N
  let zP := (stalk P).obj ((push i).obj N)
  let mn := (n : ℤ)
  let md := (d : ℤ)
  let a := homAdjunctionOnPlus G B
  let b : m⟦mn⟧ ≅ z⟦md⟧ := schemeComparison K E hE
  let c := (exactPushStalkValue i).app N
  have hc : j.map c.hom = (viaPushSingle A N).hom := by
    change j.map (j.preimage _) = _
    rw [Functor.map_preimage]
    rfl
  have hComm (s : ℤ) (Y : DerivedCategory.Plus Z.Modules) :
      j.map ((T.commShiftIso s).hom.app Y) ≫ (j.commShiftIso s).hom.app (T.obj Y) =
        DP.map ((l.commShiftIso s).hom.app Y) ≫ (DP.commShiftIso s).hom.app (l.obj Y) := by
    have h₀ : ∃ h, T = ObjectProperty.lift DerivedCategory.TStructure.t.plus (l ⋙ DP) h :=
      ⟨_, rfl⟩
    obtain ⟨h, ht⟩ := h₀
    let τ := ObjectProperty.liftCompιIso DerivedCategory.TStructure.t.plus (l ⋙ DP) h
    have hτ := NatTrans.shift_app_comm τ.hom s Y
    have he (X : DerivedCategory.Plus Z.Modules) : τ.hom.app X = 𝟙 _ := rfl
    erw [he, he, (shiftFunctor (DC P) s).map_id, Category.comp_id, Category.id_comp] at hτ
    exact ((Functor.commShiftIso_comp_hom_app T j s Y).symm.trans hτ).trans
      (Functor.commShiftIso_comp_hom_app l DP s Y)
  have hn :
      (j.commShiftIso mn).inv.app M ≫ j.map ((shiftFunctor _ mn).map a.hom) ≫
        j.map ((T.commShiftIso mn).inv.app m) =
      (shiftFunctor _ mn).map (j.map a.hom) ≫
        (DP.commShiftIso mn).inv.app (l.obj m) ≫ DP.map ((l.commShiftIso mn).inv.app m) := by
    rw [← reassoc_of% (j.commShiftIso_inv_naturality a.hom mn)]
    congr 1
    let e := j.mapIso ((T.commShiftIso mn).app m) ≪≫ (j.commShiftIso mn).app (T.obj m)
    let f := DP.mapIso ((l.commShiftIso mn).app m) ≪≫ (DP.commShiftIso mn).app (l.obj m)
    have hh : e = f := Iso.ext (hComm mn m)
    exact congrArg Iso.inv hh
  have hd :
      j.map ((T.commShiftIso md).hom.app z) ≫
        j.map ((shiftFunctor _ md).map c.hom) ≫ (j.commShiftIso md).hom.app zP =
      DP.map ((l.commShiftIso md).hom.app z) ≫
        (DP.commShiftIso md).hom.app (l.obj z) ≫ (shiftFunctor _ md).map (viaPushSingle A N).hom := by
    have h₁ : j.map ((shiftFunctor _ md).map c.hom) ≫ (j.commShiftIso md).hom.app zP =
        (j.commShiftIso md).hom.app (T.obj z) ≫ (shiftFunctor _ md).map (viaPushSingle A N).hom := by
      exact (j.commShiftIso_hom_naturality c.hom md).trans
        (congrArg (fun f => (j.commShiftIso md).hom.app (T.obj z) ≫ (shiftFunctor _ md).map f) hc)
    rw [h₁, ← Category.assoc, hComm md z, Category.assoc]
  dsimp only
  apply Iso.ext
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Functor.mapIso_hom,
    Functor.map_comp, Category.assoc]
  change (K.compare E hE).hom =
    (j.commShiftIso mn).inv.app M ≫ j.map ((shiftFunctor _ mn).map a.hom) ≫
      j.map ((T.commShiftIso mn).inv.app m) ≫ DP.map (l.map b.hom) ≫
      j.map ((T.commShiftIso md).hom.app z) ≫ j.map ((shiftFunctor _ md).map c.hom) ≫
      (j.commShiftIso md).hom.app zP
  rw [reassoc_of% hn, hd]
  let V := homModel S B J
  let eZ := l.mapIso ((D.model Z).app (op B, J)) ≪≫
    (DerivedCategory.Plus.QCompιIso Z.Modules).app V
  let Q := DerivedCategory.Q (C := P.Modules)
  let e₀ := (push i).mapDerivedCategoryFactors
  let u := (K.tensorModel E hE).hom
  let eP := j.mapIso ((D.model P).app (op (pushBounded i B), I)) ≪≫
    (DerivedCategory.Plus.QCompιIso P.Modules).app (homModel S (pushBounded i B) I)
  let O := K.dualTensor E hE
  letI := O.additive
  letI := O.exactLimits
  letI := O.exactColimits
  let e₁ := O.homFunctor.mapDerivedCategoryFactors.inv.app J.obj
  let e₂ := shiftedCoefficientIso K.shifted O
  have ha : j.map a.hom = eP.hom ≫ Q.map (G.complexIso B).hom ≫
      e₀.inv.app V.obj ≫ DP.map eZ.inv := by
    simpa only [eP, eZ, Iso.trans_hom, Iso.trans_inv, Functor.mapIso_hom, Functor.mapIso_inv,
      Iso.app_hom, Iso.app_inv, Category.assoc] using homAdjunctionOnPlus_map G B
  have hb : l.map b.hom = (l.commShiftIso mn).hom.app m ≫
      (shiftFunctor _ mn).map eZ.hom ≫
      (shiftFunctor _ mn).map (DerivedCategory.Q.map u) ≫
      (shiftFunctor _ mn).map e₁ ≫ e₂.hom ≫ (l.commShiftIso md).inv.app z := by
    have h : l.map b.hom = _ := l.map_preimage _
    simpa only [eZ, e₁, e₂, Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv,
      Functor.mapIso_hom, Functor.map_comp, Category.assoc] using h
  rw [ha, hb]
  simp only [Functor.map_comp, Category.assoc]
  have hcancel (s : ℤ) (Y : DerivedCategory.Plus Z.Modules) :
      DP.map ((l.commShiftIso s).inv.app Y) ≫ DP.map ((l.commShiftIso s).hom.app Y) =
        𝟙 (DP.obj ((shiftFunctor _ s).obj (l.obj Y))) := by
    rw [← DP.map_comp, Iso.inv_hom_id_app]
    exact DP.map_id _
  erw [reassoc_of% (hcancel mn m),
    reassoc_of% (hcancel md z)]
  erw [reassoc_of% (DP.commShiftIso_inv_naturality eZ.inv mn)]
  have hZ : DP.map ((shiftFunctor _ mn).map eZ.inv) ≫ DP.map ((shiftFunctor _ mn).map eZ.hom) =
      𝟙 _ := by
    rw [← DP.map_comp, ← Functor.map_comp, eZ.inv_hom_id]
    exact (congrArg DP.map ((shiftFunctor (DC Z) mn).map_id _)).trans (DP.map_id _)
  erw [reassoc_of% hZ]
  erw [← reassoc_of% (DP.commShiftIso_inv_naturality (DerivedCategory.Q.map u) mn)]
  erw [← reassoc_of% (DP.commShiftIso_inv_naturality e₁ mn)]
  have hT : e₀.inv.app V.obj ≫ DP.map (DerivedCategory.Q.map u) =
      Q.map ((pushComplex i).map u) ≫ e₀.inv.app _ := (e₀.inv.naturality u).symm
  have hT' := congrArg (shiftFunctor (DC P) mn).map hT
  simp only [Functor.map_comp] at hT'
  erw [reassoc_of% hT']
  rw [K.compare_eq E hE]
  simp only [eP, e₂, shiftedCoefficientIso, Iso.trans_hom, Iso.symm_hom, Iso.app_hom,
    Iso.app_inv, Functor.mapIso_hom, Functor.map_comp, Category.assoc]
  rfl

end RegularComparisonFactors

section PlusComparisonFactors

open Specs.SchemeFoundations.ClosedPushforwardTraceSections (exactPush exactPushStalkValue)

variable {Z P : Scheme.{u}} {i : Z ⟶ P} {k : Type u} [Field k]
variable {p : P ⟶ Spec (CommRingCat.of k)}
variable {A : ClosedAdjunction i} {H : InternalMaps.{u}} {F : ClosedHom A H}
variable {S : SignedModel H} {D : DerivedModel H S} {C : SectionsComparison D}
variable {I : InjectiveComplex P} {L : InjectiveAdjunction A I} {G : HomAdjunction F C L}
variable {n d : ℕ}

theorem comparisonOnPlus_factors (K : DualizingComparison (p := p) F G n d)
    (ρ : (single P).obj (ωP p n) ≅ DerivedCategory.Q.obj I.obj)
    (E : Z.Modules) (hE : IsFiniteLocallyFree E) :
    letI := A.exactPush
    let B := (singleBounded Z 0).obj E
    let T := exactPush i
    let m := rHomModel D B (asInjective L)
    let N := tensor (dual E) (ωZ i p d)
    let z := (stalk Z).obj N
    let V := homInSecond D (pushedSource i E)
    letI := D.secondShift (pushedSource i E)
    comparisonOnPlus K ρ E hE =
      V.mapIso (shiftedAugmentation ρ) ≪≫
      (V.commShiftIso (n : ℤ)).app ((injectiveQ P).obj I) ≪≫
      (shiftFunctor _ (n : ℤ)).mapIso (homAdjunctionOnPlus G B) ≪≫
      (T.commShiftIso (n : ℤ)).symm.app m ≪≫ T.mapIso (schemeComparison K E hE) ≪≫
      (T.commShiftIso (d : ℤ)).app z ≪≫
      (shiftFunctor _ (d : ℤ)).mapIso ((exactPushStalkValue i).app N) := by
  letI := A.exactPush
  let B := (singleBounded Z 0).obj E
  let T := exactPush i
  let m := rHomModel D B (asInjective L)
  let M := rHomModel D (pushBounded i B) I
  let N := tensor (dual E) (ωZ i p d)
  let z := (stalk Z).obj N
  let zP := (stalk P).obj ((push i).obj N)
  let mn := (n : ℤ)
  let md := (d : ℤ)
  let V := homInSecond D (pushedSource i E)
  letI : V.CommShift ℤ := D.secondShift (pushedSource i E)
  let j := DerivedCategory.Plus.ι (C := P.Modules)
  let e := (shiftFunctor _ mn).mapIso (homAdjunctionOnPlus G B) ≪≫
      (T.commShiftIso mn).symm.app m ≪≫ T.mapIso (schemeComparison K E hE) ≪≫
      (T.commShiftIso md).app z ≪≫
      (shiftFunctor _ md).mapIso ((exactPushStalkValue i).app N)
  have hh : j.preimageIso (((j.commShiftIso mn).app M) ≪≫ K.compare E hE ≪≫
      (j.commShiftIso md).symm.app zP) = e := by
    apply Iso.ext
    apply j.map_injective
    change j.map (j.preimage _) = _
    rw [j.map_preimage, compare_factors_through_scheme K E hE]
    change (j.commShiftIso mn).hom.app M ≫ ((j.commShiftIso mn).inv.app M ≫
      j.map e.hom ≫ (j.commShiftIso md).hom.app zP) ≫ (j.commShiftIso md).inv.app zP = _
    erw [Category.assoc, Iso.hom_inv_id_app_assoc, Category.assoc, Iso.hom_inv_id_app,
      Category.comp_id]
  change V.mapIso (shiftedAugmentation ρ) ≪≫ (V.commShiftIso mn).app ((injectiveQ P).obj I) ≪≫
    j.preimageIso (((j.commShiftIso mn).app M) ≪≫ K.compare E hE ≪≫
      (j.commShiftIso md).symm.app zP) = _
  rw [hh]

end PlusComparisonFactors

private theorem sectionsComparison_shift_transport
    {V W Y : Type*} [Category* V] [Category* W] [Category* Y]
    [HasShift V ℤ] [HasShift W ℤ] [HasShift Y ℤ]
    (T : V ⥤ W) (P₁ : W ⥤ Y) (Z₁ : V ⥤ Y)
    [T.CommShift ℤ] [P₁.CommShift ℤ] [Z₁.CommShift ℤ]
    (e : T ⋙ P₁ ≅ Z₁) [e.hom.CommShift ℤ]
    {M : W} {m z : V} (n d : ℤ) (a : M ⟶ T.obj m) (g : m⟦n⟧ ⟶ z⟦d⟧) :
    P₁.map ((shiftFunctor _ n).map a ≫ (T.commShiftIso n).inv.app m ≫ T.map g ≫
        (T.commShiftIso d).hom.app z) ≫ (P₁.commShiftIso d).hom.app (T.obj z) ≫
        (shiftFunctor _ d).map (e.hom.app z) =
      (P₁.commShiftIso n).hom.app M ≫
        (shiftFunctor _ n).map (P₁.map a ≫ e.hom.app m) ≫
        (Z₁.commShiftIso n).inv.app m ≫ Z₁.map g ≫ (Z₁.commShiftIso d).hom.app z := by
  have hd := e.hom.shift_app_comm d z
  have hn := e.hom.app_shift n m
  have hg := e.hom.naturality g
  simp only [Functor.commShiftIso_comp_hom_app, Functor.comp_obj, Category.assoc] at hd
  simp only [Functor.commShiftIso_comp_hom_app, Functor.comp_obj, Category.assoc] at hn
  simp only [Functor.comp_map] at hg
  simp only [Functor.map_comp, Category.assoc]
  rw [hd, reassoc_of% hg, hn]
  simp only [Category.assoc]
  have hc : P₁.map ((T.commShiftIso n).inv.app m) ≫
      P₁.map ((T.commShiftIso n).hom.app m) = 𝟙 _ := by
    rw [← P₁.map_comp, Iso.inv_hom_id_app, P₁.map_id]
  rw [reassoc_of% hc, P₁.commShiftIso_hom_naturality_assoc]


/-- Apply the closed-sections shift identity after including the scalar
bounded-below derived category into the full derived category. -/
private theorem sectionsComparison_shift_transport_of_comp
    {U V W Y : Type*} [Category* U] [Category* V] [Category* W] [Category* Y]
    [HasShift U ℤ] [HasShift V ℤ] [HasShift W ℤ] [HasShift Y ℤ]
    (T : U ⥤ V) (P₁ : V ⥤ W) (Z₁ : U ⥤ W) (j : W ⥤ Y)
    [T.CommShift ℤ] [P₁.CommShift ℤ] [Z₁.CommShift ℤ] [j.CommShift ℤ]
    (e : T ⋙ P₁ ≅ Z₁) [e.hom.CommShift ℤ]
    {M zP : V} {m z : U} (n d : ℤ) (a : M ⟶ T.obj m)
    (g : m⟦n⟧ ⟶ z⟦d⟧) (c : T.obj z ≅ zP) :
    let P₂ := P₁ ⋙ j
    let Z₂ := Z₁ ⋙ j
    P₂.map ((shiftFunctor _ n).map a ≫ (T.commShiftIso n).inv.app m ≫ T.map g ≫
        (T.commShiftIso d).hom.app z ≫ (shiftFunctor _ d).map c.hom) ≫
        (P₂.commShiftIso d).hom.app zP ≫
        (shiftFunctor _ d).map (P₂.map c.inv ≫ j.map (e.hom.app z)) =
      (P₂.commShiftIso n).hom.app M ≫
        (shiftFunctor _ n).map (P₂.map a ≫ j.map (e.hom.app m)) ≫
        (Z₂.commShiftIso n).inv.app m ≫ Z₂.map g ≫ (Z₂.commShiftIso d).hom.app z := by
  let P₂ := P₁ ⋙ j
  let Z₂ := Z₁ ⋙ j
  let e' : T ⋙ P₂ ≅ Z₂ := (Functor.associator T P₁ j).symm ≪≫ isoWhiskerRight e j
  have : e'.hom.CommShift ℤ := by
    change NatTrans.CommShift ((Functor.associator T P₁ j).inv ≫ Functor.whiskerRight e.hom j) ℤ
    infer_instance
  have h := sectionsComparison_shift_transport T P₂ Z₂ e' n d a g
  have he (x : U) : e'.hom.app x = j.map (e.hom.app x) := by
    change 𝟙 _ ≫ j.map (e.hom.app x) = _
    exact Category.id_comp _
  rw [he, he] at h
  change P₂.map _ ≫ (P₂.commShiftIso d).hom.app zP ≫
      (shiftFunctor _ d).map (P₂.map c.inv ≫ j.map (e.hom.app z)) = _
  simp only [Functor.map_comp, Category.assoc]
  rw [P₂.commShiftIso_hom_naturality_assoc]
  have hc : (shiftFunctor _ d).map (P₂.map c.hom) ≫
      (shiftFunctor _ d).map (P₂.map c.inv) = 𝟙 _ := by
    rw [← Functor.map_comp, ← Functor.map_comp, c.hom_inv_id, P₂.map_id, (shiftFunctor Y d).map_id]
  rw [reassoc_of% hc]
  simpa only [Functor.map_comp, Category.assoc] using h

section SectionsClassFactors

variable {k : Type u} [Field k] {Z P : Scheme.{u}} {i : Z ⟶ P}
variable {p : P ⟶ Spec (CommRingCat.of k)}
variable {A : ClosedAdjunction i} {H : InternalMaps.{u}} {F : ClosedHom A H}
variable {S : SignedModel H} {D : DerivedModel H S} {C : SectionsComparison D}
variable {I : InjectiveComplex P} {L : InjectiveAdjunction A I} {G : HomAdjunction F C L}
variable {n d : ℕ}

set_option maxHeartbeats 1600000 in
/-- The shifted comparison on scalar sections factors through the unshifted
Hom adjunction followed by the coefficient comparison on the scheme. -/
private theorem comparisonOnSections_factors (K : DualizingComparison (p := p) F G n d)
    (ρ : (single P).obj (ωP p n) ≅ DerivedCategory.Q.obj I.obj)
    (E : Z.Modules) (hE : IsFiniteLocallyFree E)
    (e : letI := A.exactPush; sectionsPushIsoType i p)
    (he : letI := A.exactPush; OnComplex i p e) :
    letI := A.exactPush
    let B := (singleBounded Z 0).obj E
    let M := rHomModel D (pushBounded i B) I
    let m := rHomModel D B (asInjective L)
    let z := (stalk Z).obj (tensor (dual E) (ωZ i p d))
    let V := homInSecond D (pushedSource i E)
    let V₀ := (stalk P).obj (ωP p n)⟦(n : ℤ)⟧
    letI : V.CommShift ℤ := D.secondShift (pushedSource i E)
    let a : ShiftedHom (V.obj V₀) M (n : ℤ) :=
      V.map (shiftedAugmentation ρ).hom ≫ (V.commShiftIso (n : ℤ)).hom.app ((injectiveQ P).obj I)
    let η := homAdjunctionOnSections G p B e
    let P₂ := baseSections p
    let Z₂ := baseSections (i ≫ p)
    let c : ShiftedHom ((Z₂.obj m)⟦(n : ℤ)⟧) (Z₂.obj z) (d : ℤ) :=
      (Z₂.commShiftIso (n : ℤ)).inv.app m ≫
        (show ShiftedHom (m⟦(n : ℤ)⟧) z (d : ℤ) from (schemeComparison K E hE).hom).map Z₂
    (comparisonOnSections K ρ E hE e).hom =
      a.map P₂ ≫ (shiftFunctor _ (n : ℤ)).map η.hom ≫ c := by
  letI := A.exactPush
  let B := (singleBounded Z 0).obj E
  let V := homInSecond D (pushedSource i E)
  letI : V.CommShift ℤ := D.secondShift (pushedSource i E)
  let N := tensor (dual E) (ωZ i p d)
  let P₂ := baseSections p
  let Z₂ := baseSections (i ≫ p)
  let j := DerivedCategory.Plus.ι (C := ModuleCat.{u} (CommRingCat.of k))
  letI := instCommShiftPlusModulesModuleCatCarrierDerivedGlobalSectionsInt (A := CommRingCat.of k) p
  letI := instCommShiftPlusModulesModuleCatCarrierDerivedGlobalSectionsInt (A := CommRingCat.of k) (i ≫ p)
  have : e.hom.CommShift ℤ := by
    rw [SchemeFoundations.ClosedPushforwardTraceSections.sectionsPushIso_unique i p e (fun J _ => he J)]
    exact SchemeFoundations.ClosedPushforwardTraceSections.instCommShiftPlusModulesModuleCatCarrierHomFunctorSectionsPushIsoInt (A := CommRingCat.of k) i p
  have h := sectionsComparison_shift_transport_of_comp (exactPush i)
    (derivedGlobalSections p) (derivedGlobalSections (i ≫ p)) j e
    (n : ℤ) (d : ℤ) (homAdjunctionOnPlus G B).hom (schemeComparison K E hE).hom
    ((exactPushStalkValue i).app N)
  dsimp only
  unfold comparisonOnSections
  rw [comparisonOnPlus_factors K ρ E hE]
  simp only [homAdjunctionOnSections, ShiftedHom.map, sectionsStalkIso, Iso.trans_hom,
    Iso.symm_hom, Iso.app_hom, Functor.mapIso_hom, Functor.map_comp, Category.assoc]
  have hf := congrArg (fun f => P₂.map (V.map (shiftedAugmentation ρ).hom) ≫
    P₂.map ((V.commShiftIso (n : ℤ)).hom.app ((injectiveQ P).obj I)) ≫ f) h
  simp only [Functor.map_comp, Category.assoc] at hf
  exact hf

end SectionsClassFactors

/-- Reindexing cohomology commutes with the intermediate comparison. -/
private theorem shiftedClass_factor {V W : Type*} [Category* V] [Category* W] [HasShift V ℤ]
    (H : V ⥤ W) [H.ShiftSequence ℤ] {M N N' Y : V}
    {n d r s b : ℤ} (hs : n + r = s) (hb : d + r = b)
    (a : ShiftedHom M N n) (e : N ⟶ N') (c : ShiftedHom (N'⟦n⟧) Y d) :
    H.shiftMap (a ≫ (shiftFunctor _ n).map e ≫ c) r b hb =
      H.shiftMap a r s hs ≫ (H.shift s).map e ≫
        (H.shiftIso n r s hs).inv.app N' ≫ H.shiftMap c r b hb := by
  rw [Functor.shiftMap_comp', Functor.shiftMap_comp']
  simp only [Functor.shiftMap, Category.assoc]
  rw [← H.shiftIso_hom_naturality_assoc, Iso.hom_inv_id_app_assoc]

private theorem shiftedClass_inverse {V : Type*} [Category* V] [HasShift V ℤ]
    {R : Type*} [Ring R]
    (H : V ⥤ ModuleCat R) [H.ShiftSequence ℤ] {M N N' Y : V}
    {n d r s b : ℤ} (hs : n + r = s) (hb : d + r = b)
    (q : M ≅ Y⟦d⟧)
    (a : ShiftedHom M N n) (e : N ⟶ N') (c : ShiftedHom (N'⟦n⟧) Y d)
    (hq : q.hom = a ≫ (shiftFunctor _ n).map e ≫ c)
    (y : (H.shift b).obj Y) (u : (H.shift s).obj N')
    (hu : (H.shift s).map e
      (H.shiftMap a r s hs ((H.shift r).map q.inv ((H.shiftIso d r b hb).inv.app Y y))) = u) :
    H.shiftMap c r b hb ((H.shiftIso n r s hs).inv.app N' u) = y := by
  have hf :
      (H.shiftIso d r b hb).inv.app Y ≫ (H.shift r).map q.inv ≫
        H.shiftMap a r s hs ≫ (H.shift s).map e ≫
        (H.shiftIso n r s hs).inv.app N' ≫ H.shiftMap c r b hb = 𝟙 _ := by
    rw [← shiftedClass_factor H hs hb a e c, ← hq, Functor.shiftMap,
      ← Functor.map_comp_assoc, Iso.inv_hom_id, (H.shift r).map_id, Category.id_comp,
      Iso.inv_hom_id_app]
  have hf' := congr($hf y)
  simp only [ModuleCat.comp_apply, ModuleCat.id_apply] at hf'
  exact (congrArg (fun w => H.shiftMap c r b hb ((H.shiftIso n r s hs).inv.app N' w)) hu).symm.trans hf'

set_option maxHeartbeats 1500000 in
/-- The scalar and Čech transports identify the ambient class with the adjoint
of the normalized map into the shifted canonical sheaf. -/
theorem classComparison_conditional
    (ambient : ambientTransportType.{u})
    (scheme : schemeCechComparisonType.{u}) : classComparisonType.{u} := by
  intro k hk Z P i p A H F S D C I L G n d K ρ hρ hC e he E hE J hJ U eČ hW T r b hb y
    ρ₀ V₀ β y₀ y₁ x
  letI := A.exactPush
  let B := (singleBounded Z 0).obj E
  let JZ := asInjective L
  let M := rHomModel D (pushBounded i B) I
  let m := rHomModel D B JZ
  let N := tensor (dual E) (ωZ i p d)
  let s := (n : ℤ) + r
  let V := homInSecond D (pushedSource i E)
  letI : V.CommShift ℤ := D.secondShift (pushedSource i E)
  let a : ShiftedHom (V.obj V₀) M (n : ℤ) :=
    V.map (shiftedAugmentation ρ₀).hom ≫ (V.commShiftIso (n : ℤ)).hom.app ((injectiveQ P).obj I)
  let η := homAdjunctionOnSections G p B e
  let Z₁ := baseSections (i ≫ p)
  let z := (stalk Z).obj N
  let c : ShiftedHom ((Z₁.obj m)⟦(n : ℤ)⟧) (Z₁.obj z) (d : ℤ) :=
    (Z₁.commShiftIso (n : ℤ)).inv.app m ≫
      (show ShiftedHom (m⟦(n : ℤ)⟧) z (d : ℤ) from (schemeComparison K E hE).hom).map Z₁
  let H₀ := HScalar (CommRingCat.of k) 0
  let q := comparisonOnSections K ρ₀ E hE e
  have hfactor : q.hom = a.map (baseSections p) ≫ (shiftFunctor _ (n : ℤ)).map η.hom ≫ c :=
    comparisonOnSections_factors K ρ₀ E hE e he
  obtain ⟨t, ht₁, ht₂⟩ := ambient p G ρ hC e he E r x
  have hscalar : H₀.shiftMap c r (b : ℤ) hb
      ((H₀.shiftIso (n : ℤ) r s rfl).inv.app (Z₁.obj m)
        (schemeClass (i ≫ p) D B JZ s t)) = y₀ := by
    apply shiftedClass_inverse H₀ rfl hb q (a.map (baseSections p)) η.hom c hfactor y₀
    refine ht₁.trans ?_
    simp only [schemeClass, ModuleCat.comp_apply]
    rfl
  have hcech := scheme K E hE T r b hb y t hscalar
  let βr := β ≫ (shiftFunctorAdd' _ (d : ℤ) r (b : ℤ) hb).hom.app _
  apply (projectiveAdjoint_class_iff (C := C) K ρ₀ E r βr x).mpr
  change C.comparison ⊤ ((boundedQ Z).obj B) ((injectiveQ Z).obj JZ) s
    ((G.hyperIso B s).hom
      (unshiftAmbientClass p C (pushedSource i E) (n : ℤ) r (shiftedAugmentation ρ₀) x)) = _
  rw [ht₂]
  simpa only [βr, Category.assoc] using hcech

end SchemeFoundations.RegularEmbeddingDerivedClassComparison

universe v8_closure_e49152882a8a457c_u0
theorem _root_.«SchemeFoundations».«RegularEmbeddingDerivedClassComparison».«classComparison» : _root_.«Specs».«SchemeFoundations».«RegularEmbeddingDerivedClassComparison».«classComparisonType».{v8_closure_e49152882a8a457c_u0} :=
  @_root_.«SchemeFoundations».«RegularEmbeddingDerivedClassComparison».«classComparison_conditional».{v8_closure_e49152882a8a457c_u0} (@_root_.«SchemeFoundations».«RegularEmbeddingAmbientClassTransport».«ambientTransport».{v8_closure_e49152882a8a457c_u0}) (@_root_.«SchemeFoundations».«RegularEmbeddingSchemeCechClass».«schemeCechComparison».{v8_closure_e49152882a8a457c_u0})
theorem _root_.«SchemeFoundations».«RegularEmbeddingDerivedClassComparison».«comparisonNaturality» : _root_.«Specs».«SchemeFoundations».«RegularEmbeddingDerivedClassComparison».«comparisonNaturalityType».{v8_closure_e49152882a8a457c_u0} :=
  @_root_.«SchemeFoundations».«RegularEmbeddingDerivedClassComparison».«comparisonNaturality_conditional».{v8_closure_e49152882a8a457c_u0}
