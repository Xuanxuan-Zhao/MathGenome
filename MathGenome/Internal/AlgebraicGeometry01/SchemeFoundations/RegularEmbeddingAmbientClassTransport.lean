import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.RegularEmbeddingAmbientClassTransport
import MathGenome.Internal.AdvancedHomologicalAlgebra.AdvancedHomologicalAlgebra.GroupHochschildSerre
import Batteries.Tactic.OpenPrivate

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Functor CategoryTheory.Limits Opposite
open scoped AlgebraicGeometry

universe u

namespace SchemeFoundations.RegularEmbeddingAmbientClassTransport

open Specs.SchemeFoundations.RegularEmbeddingAmbientClassTransport
open Specs.SchemeFoundations.DerivedSheafHom
open Specs.SchemeFoundations.RegularEmbeddingDualizingSheaf
open Specs.SchemeFoundations.ClosedPushforwardTraceSections
  (globalSections derivedGlobalSections sectionsPushIsoType OnComplex sectionsCompIso pushModelIso exactPush)
open _root_.SchemeFoundations.DerivedSchemeSections (sections baseScalars)
open Specs.AdvancedHomologicalAlgebra.RightDerivedComposition (comparisonValue)
open AdvancedHomologicalAlgebra.DerivedSectionsComposition (exactDerivedIdentification)
open AdvancedHomologicalAlgebra.ExactFunctorLocalization (cohomologyIso plusRestriction)

open private compositionUnit_app from
  MathGenome.Internal.AdvancedHomologicalAlgebra.AdvancedHomologicalAlgebra.GroupHochschildSerre
open private exactDerivedIdentification_on_complex cohomologyIso_on_complex from
  MathGenome.Internal.AdvancedHomologicalAlgebra.AdvancedHomologicalAlgebra.DerivedSectionsComposition

attribute [local instance] HasDerivedCategory.standard
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

section ModelComparison

variable {Z P : Scheme.{u}} {i : Z ⟶ P} {A : ClosedAdjunction i}
variable {H : InternalMaps.{u}} {F : ClosedHom A H}
variable {S : SignedModel H} {D : DerivedModel H S} {C : SectionsComparison D}
variable {I : InjectiveComplex P} {L : InjectiveAdjunction A I}
variable {k : Type u} [Field k]

private theorem derivedPostcomposeUnit {V W Y : Type*} [Category* V] [Abelian V]
    [EnoughInjectives V] [Category* W] [Abelian W] [EnoughInjectives W]
    [Category* Y] [Abelian Y]
    (F : V ⥤ W) [F.Additive] (T : W ⥤ Y) [T.Additive] [PreservesFiniteLimits T]
    [PreservesFiniteColimits T] (K : CochainComplex.Plus V) :
    let N := F.mapCochainComplexPlus.obj K
    let φ := (comparisonValue F T).app (DerivedCategory.Plus.Q.obj K) ≫
      (exactDerivedIdentification T).hom.app
        (F.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj K))
    DerivedCategory.Plus.ι.map ((F ⋙ T).rightDerivedFunctorPlusUnit.app K ≫ φ) =
      T.mapDerivedCategoryFactors.inv.app N.obj ≫
      T.mapDerivedCategory.map (DerivedCategory.Plus.ι.map (F.rightDerivedFunctorPlusUnit.app K)) := by
  let N := F.mapCochainComplexPlus.obj K
  let u := F.rightDerivedFunctorPlusUnit.app K
  let e := (exactDerivedIdentification T).hom
  let j := DerivedCategory.Plus.ι (C := Y)
  have h := compositionUnit_app F T K
  have ht : j.map (T.rightDerivedFunctorPlusUnit.app N ≫ e.app (DerivedCategory.Plus.Q.obj N)) =
      T.mapDerivedCategoryFactors.inv.app N.obj := by
    have h' := exactDerivedIdentification_on_complex T N
    simp only [isoWhiskerRight_hom, Iso.trans_hom, Functor.whiskerRight_app,
      plusRestriction, Iso.refl_hom, Category.comp_id] at h'
    rw [Functor.map_comp]
    exact h'
  change j.map ((F ⋙ T).rightDerivedFunctorPlusUnit.app K ≫
    (comparisonValue F T).app (DerivedCategory.Plus.Q.obj K) ≫ e.app _) = _
  rw [← Category.assoc, h, Category.assoc]
  change j.map (T.rightDerivedFunctorPlusUnit.app N ≫ T.rightDerivedFunctorPlus.map u ≫ e.app _) = _
  rw [e.naturality u, ← Category.assoc, Functor.map_comp]
  change j.map (T.rightDerivedFunctorPlusUnit.app N ≫ e.app (DerivedCategory.Plus.Q.obj N)) ≫
    T.mapDerivedCategory.map (DerivedCategory.Plus.ι.map u) = _
  rw [ht]

/-- Canonical scalar restriction on the homology of the underived section
complex commutes with the derived-sections unit. -/
private theorem canonicalBaseComparison_onComplex {k : Type u} [Field k]
    (p : P ⟶ Spec (CommRingCat.of k)) (C : SectionsComparison D)
    (hC : HasCanonicalBaseComparison C p) (K : CochainComplex.Plus P.Modules) (r : ℤ) :
    let T := baseScalars p (⊤ : P.Opens)
    let N := (moduleSections (⊤ : P.Opens)).obj K.obj
    letI : T.Additive := by unfold T baseScalars; infer_instance
    letI : PreservesFiniteLimits T := by unfold T baseScalars; infer_instance
    letI : PreservesFiniteColimits T := by unfold T baseScalars; infer_instance
    let W := sections (⊤ : P.Opens)
    letI : W.Additive := inferInstanceAs ((sections (⊤ : P.Opens)).Additive)
    sectionHomologyUnit (W ⋙ T) K r ≫ (C.baseIso p ⊤ r).hom.app (DerivedCategory.Plus.Q.obj K) =
      ((N.sc r).mapHomologyIso T).hom ≫ T.map (sectionHomologyUnit W K r) := by
  let T := baseScalars p (⊤ : P.Opens)
  let N := (moduleSections (⊤ : P.Opens)).obj K.obj
  letI : T.Additive := by unfold T baseScalars; infer_instance
  letI : PreservesFiniteLimits T := by unfold T baseScalars; infer_instance
  letI : PreservesFiniteColimits T := by unfold T baseScalars; infer_instance
  let W := sections (⊤ : P.Opens)
  letI : W.Additive := inferInstanceAs ((sections (⊤ : P.Opens)).Additive)
  let Hk := DerivedCategory.homologyFunctor (ModuleCat.{u} k) r
  let HR := DerivedCategory.homologyFunctor (ModuleCat.{u} Γ(P, (⊤ : P.Opens))) r
  let u := DerivedCategory.Plus.ι.map (W.rightDerivedFunctorPlusUnit.app K)
  let φ := (comparisonValue W T).app (DerivedCategory.Plus.Q.obj K) ≫
    (exactDerivedIdentification T).hom.app (W.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj K))
  have h := hC r (DerivedCategory.Plus.Q.obj K)
  change (C.baseIso p ⊤ r).hom.app (DerivedCategory.Plus.Q.obj K) =
    Hk.map (DerivedCategory.Plus.ι.map φ) ≫
      (cohomologyIso T r).hom.app (DerivedCategory.Plus.ι.obj
        (W.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj K))) at h
  erw [h]
  change (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} k) r).inv.app
      ((T.mapHomologicalComplex (.up ℤ)).obj N) ≫
      Hk.map (DerivedCategory.Plus.ι.map ((W ⋙ T).rightDerivedFunctorPlusUnit.app K)) ≫
      Hk.map (DerivedCategory.Plus.ι.map φ) ≫
      (cohomologyIso T r).hom.app (DerivedCategory.Plus.ι.obj
        (W.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj K))) =
    ((N.sc r).mapHomologyIso T).hom ≫
      T.map ((DerivedCategory.homologyFunctorFactors _ r).inv.app N ≫ HR.map u)
  have hφ : Hk.map (DerivedCategory.Plus.ι.map ((W ⋙ T).rightDerivedFunctorPlusUnit.app K)) ≫
        Hk.map (DerivedCategory.Plus.ι.map φ) =
      Hk.map (T.mapDerivedCategoryFactors.inv.app N) ≫ Hk.map (T.mapDerivedCategory.map u) := by
    rw [← Hk.map_comp, ← Functor.map_comp]
    exact (congrArg Hk.map (derivedPostcomposeUnit W T K)).trans (Hk.map_comp _ _)
  rw [reassoc_of% hφ]
  have hn := (cohomologyIso T r).hom.naturality u
  change Hk.map (T.mapDerivedCategory.map u) ≫ (cohomologyIso T r).hom.app
      (DerivedCategory.Plus.ι.obj (W.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj K))) =
    (cohomologyIso T r).hom.app (DerivedCategory.Q.obj N) ≫ T.map (HR.map u) at hn
  rw [hn, cohomologyIso_on_complex T r N]
  have hcancel : Hk.map (T.mapDerivedCategoryFactors.inv.app N) ≫
      Hk.map (T.mapDerivedCategoryFactors.hom.app N) = 𝟙 _ := by
    rw [← Hk.map_comp, Iso.inv_hom_id_app, Hk.map_id]
  simp only [Category.assoc]
  erw [reassoc_of% hcancel, Iso.inv_hom_id_app_assoc, T.map_comp]

/-- Normalization of the closed-sections comparison on the homology of
the two section complexes. -/
private theorem closedSections_onHomology {R : CommRingCat.{u}} (i : Z ⟶ P) (p : P ⟶ Spec R)
    [PreservesFiniteColimits (push i)] (e : sectionsPushIsoType i p) (he : OnComplex i p e)
    (K : CochainComplex.Plus Z.Modules) (r : ℤ) :
    let k := (push i).mapCochainComplexPlus.obj K
    let H := DerivedCategory.Plus.homologyFunctor (ModuleCat.{u} R) r
    sectionHomologyUnit (globalSections (i ≫ p)) K r ≫
        H.map (e.inv.app (DerivedCategory.Plus.Q.obj K)) =
      HomologicalComplex.homologyMap ((sectionsCompIso i p).inv.mapCochainComplexPlus.app K).hom r ≫
        sectionHomologyUnit (globalSections p) k r ≫
        H.map ((derivedGlobalSections p).map (pushModelIso i K).inv) := by
  let f := (sectionsCompIso i p).inv.mapCochainComplexPlus.app K
  let H := DerivedCategory.Plus.homologyFunctor (ModuleCat.{u} R) r
  let k := (push i).mapCochainComplexPlus.obj K
  have h := congrArg H.map (he K)
  simp only [Functor.map_comp] at h
  unfold sectionHomologyUnit
  simp only [Category.assoc]
  have h' : H.map ((globalSections (i ≫ p)).rightDerivedFunctorPlusUnit.app K) ≫
        H.map (e.inv.app (DerivedCategory.Plus.Q.obj K)) =
      H.map (DerivedCategory.Plus.Q.map f) ≫
        H.map ((globalSections p).rightDerivedFunctorPlusUnit.app k) ≫
          H.map ((derivedGlobalSections p).map (pushModelIso i K).inv) := h
  rw [h']
  let Hf := DerivedCategory.homologyFunctorFactors (ModuleCat.{u} R) r
  let N := ((globalSections (i ≫ p)).mapHomologicalComplex (.up ℤ)).obj K.obj
  let N' := ((globalSections p).mapHomologicalComplex (.up ℤ)).obj k.obj
  have hnat : HomologicalComplex.homologyMap f.hom r ≫ Hf.inv.app N' =
      Hf.inv.app N ≫ H.map (DerivedCategory.Plus.Q.map f) := Hf.inv.naturality f.hom
  change Hf.inv.app N ≫ H.map (DerivedCategory.Plus.Q.map f) ≫ _ =
      HomologicalComplex.homologyMap f.hom r ≫ Hf.inv.app N' ≫ _
  rw [reassoc_of% hnat]
/-- The map to derived sections is natural in a bounded-below cochain model. -/
private theorem sectionHomologyUnit_naturality {V W : Type*}
    [Category* V] [Abelian V] [EnoughInjectives V] [Category* W] [Abelian W]
    (F : V ⥤ W) [F.Additive] {K L : CochainComplex.Plus V} (f : K ⟶ L) (r : ℤ) :
    let P := F.mapHomologicalComplex (.up ℤ)
    let B := DerivedCategory.Plus.homologyFunctor W r
    HomologicalComplex.homologyMap (P.map f.hom) r ≫ sectionHomologyUnit F L r =
      sectionHomologyUnit F K r ≫ B.map (F.rightDerivedFunctorPlus.map
        (DerivedCategory.Plus.Q.map f)) := by
  let P := F.mapHomologicalComplex (.up ℤ)
  let W₀ := F.mapCochainComplexPlus
  let Q := DerivedCategory.Plus.Q (C := V)
  let Q' := DerivedCategory.Plus.Q (C := W)
  let B := DerivedCategory.Plus.homologyFunctor W r
  let T := F.rightDerivedFunctorPlus
  let α := F.rightDerivedFunctorPlusUnit
  let β := (DerivedCategory.homologyFunctorFactors W r).inv
  have h₁ : HomologicalComplex.homologyMap (P.map f.hom) r ≫ β.app (P.obj L.obj) =
      β.app (P.obj K.obj) ≫ B.map (Q'.map (W₀.map f)) :=
    β.naturality (P.map f.hom)
  have h₂ : Q'.map (W₀.map f) ≫ α.app L = α.app K ≫ T.map (Q.map f) :=
    α.naturality f
  change HomologicalComplex.homologyMap (P.map f.hom) r ≫ β.app (P.obj L.obj) ≫
    B.map (α.app L) = (β.app (P.obj K.obj) ≫ B.map (α.app K)) ≫ B.map (T.map (Q.map f))
  erw [reassoc_of% h₁, Category.assoc, ← B.map_comp, h₂, B.map_comp]

/-- The canonical scalar comparison on the terminal open, evaluated on the
signed model and its localization isomorphism. -/
private theorem canonicalBaseComparison_onModel {k : Type u} [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
    (C : SectionsComparison D) (hC : HasCanonicalBaseComparison C p)
    (B : BoundedComplex X) (I : InjectiveComplex X) (r : ℤ) :
    let K := homModel S B I
    let T := baseScalars p (⊤ : X.Opens)
    let N := (moduleSections (⊤ : X.Opens)).obj K.obj
    let e := (D.model X).app (op B, I)
    letI : T.Additive := by unfold T baseScalars; infer_instance
    letI : PreservesFiniteLimits T := by unfold T baseScalars; infer_instance
    letI : PreservesFiniteColimits T := by unfold T baseScalars; infer_instance
    sectionHomologyUnit (globalSections p) K r ≫ (baseHypercohomology p ⊤ r).map e.inv ≫
      (C.baseIso p ⊤ r).hom.app (rHomModel D B I) =
      ((N.sc r).mapHomologyIso T).hom ≫ T.map (modelSectionMap D ⊤ B I r) := by
  let K := homModel S B I
  let T := baseScalars p (⊤ : X.Opens)
  let e := (D.model X).app (op B, I)
  letI : T.Additive := by unfold T baseScalars; infer_instance
  letI : PreservesFiniteLimits T := by unfold T baseScalars; infer_instance
  letI : PreservesFiniteColimits T := by unfold T baseScalars; infer_instance
  let a := sectionHomologyUnit (globalSections p) K r
  let N := (moduleSections (⊤ : X.Opens)).obj K.obj
  let c := ((N.sc r).mapHomologyIso T).hom
  let v := (hypercohomology (⊤ : X.Opens) r).map e.inv
  let z := sectionHomologyUnit (sections (⊤ : X.Opens)) K r
  let t₁ := (C.baseIso p ⊤ r).hom.app (DerivedCategory.Plus.Q.obj K)
  let t₂ := (C.baseIso p ⊤ r).hom.app (rHomModel D B I)
  have hn : (baseHypercohomology p ⊤ r).map e.inv ≫ t₂ = t₁ ≫ T.map v :=
    (C.baseIso p ⊤ r).hom.naturality e.inv
  have hh : a ≫ t₁ = c ≫ T.map z := canonicalBaseComparison_onComplex p C hC K r
  change a ≫ (baseHypercohomology p ⊤ r).map e.inv ≫ t₂ = c ≫ T.map _
  calc
    _ = a ≫ t₁ ≫ T.map v := congrArg (fun f => a ≫ f) hn
    _ = (a ≫ t₁) ≫ T.map v := (Category.assoc _ _ _).symm
    _ = (c ≫ T.map z) ≫ T.map v := congrArg (fun f => f ≫ T.map v) hh
    _ = c ≫ T.map (z ≫ v) := by rw [T.map_comp, Category.assoc]
    _ = _ := by
      congr 1
      have h : z ≫ v = modelSectionMap D ⊤ B I r := by
        let W := (sections (⊤ : X.Opens)).mapCochainComplexPlus.obj K
        let J := DerivedCategory.homologyFunctor (ModuleCat.{u} Γ(X, (⊤ : X.Opens))) r
        let α := (DerivedCategory.homologyFunctorFactors _ r).inv.app W.obj
        let β := (DerivedCategory.Plus.homologyFunctor _ r).map
          ((sections (⊤ : X.Opens)).rightDerivedFunctorPlusUnit.app K)
        let v' := J.map ((DerivedCategory.Plus.QCompιIso _).inv.app W)
        have hm : v' = 𝟙 (J.obj (DerivedCategory.Q.obj W.obj)) := J.map_id _
        have hh' : β ≫ v = v' ≫ β ≫ v :=
          (Category.id_comp (β ≫ v)).symm.trans (congrArg (fun f => f ≫ β ≫ v) hm.symm)
        exact (Category.assoc _ _ _).trans (congrArg (fun f => α ≫ f) hh')
      exact congrArg T.map h
set_option maxHeartbeats 1200000 in
/-- The derived global adjunction carries the ambient section unit to the
scheme section unit by the termwise closed-pushforward comparison. -/
private theorem homAdjunctionOnSections_onModel (G : HomAdjunction F C L)
    (p : P ⟶ Spec (CommRingCat.of k)) (B : BoundedComplex Z)
    (e : letI := A.exactPush; sectionsPushIsoType i p)
    (he : letI := A.exactPush; OnComplex i p e) (s : ℤ) :
    letI := A.exactPush
    let V := homModel S B (asInjective L)
    let U := homModel S (pushBounded i B) I
    let Hk := DerivedCategory.homologyFunctor (ModuleCat.{u} (CommRingCat.of k)) s
    let a := (D.model P).app (op (pushBounded i B), I)
    let b := (D.model Z).app (op B, asInjective L)
    letI : (globalSections p).Additive := by
      unfold globalSections SchemeFoundations.DerivedSchemeSections.baseScalars
      infer_instance
    letI : (globalSections (i ≫ p)).Additive := by
      unfold globalSections SchemeFoundations.DerivedSchemeSections.baseScalars
      infer_instance
    let g := ((globalSections p).mapHomologicalComplex (.up ℤ)).map (G.complexIso B).hom ≫
      ((sectionsCompIso i p).hom.mapCochainComplexPlus.app V).hom
    sectionHomologyUnit (globalSections p) U s ≫ Hk.map ((baseSections p).map a.inv) ≫
      Hk.map (homAdjunctionOnSections G p B e).hom =
    HomologicalComplex.homologyMap g s ≫ sectionHomologyUnit (globalSections (i ≫ p)) V s ≫
      Hk.map ((baseSections (i ≫ p)).map b.inv) := by
  letI := A.exactPush
  let V := homModel S B (asInjective L)
  let U := homModel S (pushBounded i B) I
  let P₀ := globalSections p
  let Z₀ := globalSections (i ≫ p)
  letI : (globalSections p).Additive := by
      unfold globalSections SchemeFoundations.DerivedSchemeSections.baseScalars
      infer_instance
  letI : (globalSections (i ≫ p)).Additive := by
      unfold globalSections SchemeFoundations.DerivedSchemeSections.baseScalars
      infer_instance
  let P₁ := derivedGlobalSections p
  let Z₁ := derivedGlobalSections (i ≫ p)
  let T := exactPush i
  let Hk := DerivedCategory.Plus.homologyFunctor (ModuleCat.{u} (CommRingCat.of k)) s
  let q := DerivedCategory.Plus.Q (C := P.Modules)
  let a := (D.model P).app (op (pushBounded i B), I)
  let b := (D.model Z).app (op B, asInjective L)
  let W := (push i).mapCochainComplexPlus.obj V
  let α : U ≅ W := (CochainComplex.Plus.ι P.Modules).preimageIso (G.complexIso B)
  have hα : α.hom.hom = (G.complexIso B).hom :=
    (CochainComplex.Plus.ι P.Modules).map_preimage _
  let e₀ := sectionsCompIso i p
  let β := e₀.hom.mapCochainComplexPlus.app V
  let γ := e₀.inv.mapCochainComplexPlus.app V
  let hP := sectionHomologyUnit P₀ U s
  let hW := sectionHomologyUnit P₀ W s
  let hZ := sectionHomologyUnit Z₀ V s
  let HP := P₀.mapHomologicalComplex (.up ℤ)
  have h₀ : P₁.map a.inv ≫ P₁.map (homAdjunctionOnPlus G B).hom =
      P₁.map (q.map α.hom) ≫ P₁.map (pushModelIso i V).inv ≫ P₁.map (T.map b.inv) := by
    change P₁.map a.inv ≫ P₁.map (a.hom ≫ q.map α.hom ≫ (pushModelIso i V).inv ≫ T.map b.inv) = _
    rw [← P₁.map_comp, Iso.inv_hom_id_assoc]
    simp only [Functor.map_comp]
  have h₁ : P₁.map (T.map b.inv) ≫ e.hom.app (rHomModel D B (asInjective L)) =
      e.hom.app (DerivedCategory.Plus.Q.obj V) ≫ Z₁.map b.inv := e.hom.naturality b.inv
  have h₂ : hZ ≫ Hk.map (e.inv.app (DerivedCategory.Plus.Q.obj V)) =
      HomologicalComplex.homologyMap γ.hom s ≫ hW ≫ Hk.map (P₁.map (pushModelIso i V).inv) :=
    closedSections_onHomology i p e he V s
  have hi : HomologicalComplex.homologyMap β.hom s ≫ HomologicalComplex.homologyMap γ.hom s =
      𝟙 _ := by
    let j := CochainComplex.Plus.ι (ModuleCat.{u} (CommRingCat.of k))
    have h : β ≫ γ = 𝟙 _ := by
      dsimp only [β, γ]
      rw [← NatTrans.comp_app, ← NatTrans.mapCochainComplexPlus_comp, e₀.hom_inv_id]
      rfl
    have h' := congrArg j.map h
    change β.hom ≫ γ.hom = 𝟙 _ at h'
    rw [← HomologicalComplex.homologyMap_comp, h', HomologicalComplex.homologyMap_id]
  have h₃ : hW ≫ Hk.map (P₁.map (pushModelIso i V).inv) ≫
      Hk.map (e.hom.app (DerivedCategory.Plus.Q.obj V)) =
      HomologicalComplex.homologyMap β.hom s ≫ hZ := by
    have h₄ := congrArg (fun f => HomologicalComplex.homologyMap β.hom s ≫ f ≫
      Hk.map (e.hom.app (DerivedCategory.Plus.Q.obj V))) h₂
    simp only [Category.assoc] at h₄
    erw [reassoc_of% hi] at h₄
    have hc : Hk.map (e.inv.app (DerivedCategory.Plus.Q.obj V)) ≫
          Hk.map (e.hom.app (DerivedCategory.Plus.Q.obj V)) = 𝟙 _ := by
      rw [← Hk.map_comp, Iso.inv_hom_id_app]
      exact Hk.map_id _
    erw [hc, Category.comp_id] at h₄
    exact h₄.symm
  have h₅ : hP ≫ Hk.map (P₁.map (q.map α.hom)) =
      HomologicalComplex.homologyMap (HP.map (G.complexIso B).hom) s ≫ hW := by
    have h := sectionHomologyUnit_naturality P₀ α.hom s
    dsimp only at h
    erw [hα] at h
    exact h.symm
  change hP ≫ Hk.map (P₁.map a.inv) ≫
      Hk.map (P₁.map (homAdjunctionOnPlus G B).hom ≫ e.hom.app _) =
    HomologicalComplex.homologyMap (HP.map (G.complexIso B).hom ≫ β.hom) s ≫
      hZ ≫ Hk.map (Z₁.map b.inv)
  rw [Hk.map_comp, ← Hk.map_comp_assoc, h₀]
  simp only [Hk.map_comp, Category.assoc, HomologicalComplex.homologyMap_comp]
  rw [← Hk.map_comp, h₁, Hk.map_comp]
  erw [reassoc_of% h₅, reassoc_of% h₃]

/-- The scalar-linear closed-sections identification acts on elements by the
restriction identifying the preimage of the terminal open with the terminal open. -/
private theorem sectionsCompIso_onSection {Z P : Scheme.{u}} {R : CommRingCat.{u}}
    (i : Z ⟶ P) (p : P ⟶ Spec R) (M : Z.Modules)
    (x : ((Scheme.Modules.pushforward i ⋙ globalSections p).obj M)) :
    (sectionsCompIso i p).hom.app M x =
      M.presheaf.map (eqToHom (show (⊤ : Z.Opens) = i ⁻¹ᵁ (⊤ : P.Opens) by simp)).op x := by
  have h : (⊤ : Z.Opens) = i ⁻¹ᵁ (⊤ : P.Opens) := rfl
  have hh : M.presheaf.map (eqToHom h).op = 𝟙 _ := by
    change M.presheaf.map (𝟙 _) = 𝟙 _
    exact M.presheaf.map_id _
  change x = M.presheaf.map (eqToHom h).op x
  rw [hh]
  rfl

/-- The normalized base-linear and additive closed-sections maps send each
cochain to the same section after the termwise Hom comparison. -/
private theorem closedSections_model_cochain {Z P : Scheme.{u}} {R : CommRingCat.{u}} (i : Z ⟶ P)
    (p : P ⟶ Spec R) (V : CochainComplex.Plus Z.Modules)
    (e : (underlyingSections (⊤ : P.Opens)).obj ((pushComplex i).obj V.obj) ≅
      (underlyingSections (⊤ : Z.Opens)).obj V.obj)
    (he : ∀ r x, e.hom.f r x =
      (V.obj.X r).presheaf.map (eqToHom (show (⊤ : Z.Opens) = i ⁻¹ᵁ (⊤ : P.Opens) by simp)).op x)
    (r : ℤ) (x : ((underlyingSections (⊤ : P.Opens)).obj ((pushComplex i).obj V.obj)).X r) :
    (((sectionsCompIso i p).hom.mapCochainComplexPlus.app V).hom.f r) x = e.hom.f r x := by
  rw [he]
  exact sectionsCompIso_onSection i p (V.obj.X r) x
/-- The canonical comparison for the homology of a short complex is compatible
with composition of exact coefficient functors. -/
private theorem mapHomologyIso_comp {V W Y : Type*} [Category* V] [Abelian V]
    [Category* W] [Abelian W] [Category* Y] [Abelian Y]
    (S : ShortComplex V)
    (F : V ⥤ W) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (G : W ⥤ Y) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G] :
    (S.mapHomologyIso (F ⋙ G)).hom =
      ((S.map F).mapHomologyIso G).hom ≫ G.map (S.mapHomologyIso F).hom := by
  let h := S.homologyData.left
  have hh := (h.map F).mapHomologyIso_eq (F := G)
  let N := S.map (F ⋙ G)
  let h₁ : N.LeftHomologyData := (h.map F).map G
  let h₂ : N.LeftHomologyData := h.map (F ⋙ G)
  have hc : h₁.cyclesIso.hom = h₂.cyclesIso.hom := by
    apply (cancel_mono h₂.i).1
    exact h₁.cyclesIso_hom_comp_i.trans h₂.cyclesIso_hom_comp_i.symm
  have h0 : ((h.map F).map G).homologyIso.hom = (h.map (F ⋙ G)).homologyIso.hom := by
    change h₁.homologyIso.hom = h₂.homologyIso.hom
    apply (cancel_epi N.homologyπ).1
    rw [h₁.homologyπ_comp_homologyIso_hom, h₂.homologyπ_comp_homologyIso_hom, hc]
    rfl
  rw [hh]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc]
  rw [h0]
  change (S.mapHomologyIso (F ⋙ G)).hom = (S.mapHomologyIso (F ⋙ G)).hom ≫
    G.map (S.mapHomologyIso F).inv ≫ G.map (S.mapHomologyIso F).hom
  rw [← G.map_comp, Iso.inv_hom_id, G.map_id]
  exact (Category.comp_id _).symm

/-- Forgetting the scalar action on section cohomology does not change the
homology identification obtained by first restricting scalars. -/
private theorem restrictScalars_mapHomologyIso {R K : Type u} [CommRing R] [CommRing K]
    (φ : K →+* R) (S : ShortComplex (ModuleCat.{u} R)) :
    let T := ModuleCat.restrictScalars.{u} φ
    let V := forget₂ (ModuleCat.{u} K) AddCommGrpCat.{u}
    ((S.map T).mapHomologyIso V).hom ≫ V.map (S.mapHomologyIso T).hom =
      (S.mapHomologyIso (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})).hom := by
  let T := ModuleCat.restrictScalars.{u} φ
  let V := forget₂ (ModuleCat.{u} K) AddCommGrpCat.{u}
  exact (mapHomologyIso_comp S T V).symm

private theorem homologyMap_forgetScalars {R R' k : Type u} [CommRing R] [CommRing R']
    [CommRing k] (φ : k →+* R) (ψ : k →+* R')
    {M : CochainComplex (ModuleCat.{u} R) ℤ} {N : CochainComplex (ModuleCat.{u} R') ℤ}
    (s : ℤ)
    (g : ((ModuleCat.restrictScalars φ).mapHomologicalComplex (.up ℤ)).obj M ⟶
      ((ModuleCat.restrictScalars ψ).mapHomologicalComplex (.up ℤ)).obj N)
    (x : M.homology s) :
    ((N.sc s).mapHomologyIso (ModuleCat.restrictScalars ψ)).hom
      (HomologicalComplex.homologyMap g s
        (((M.sc s).mapHomologyIso (ModuleCat.restrictScalars φ)).inv x)) =
    ((N.sc s).mapHomologyIso (forget₂ (ModuleCat.{u} R') AddCommGrpCat.{u})).hom
      (HomologicalComplex.homologyMap
        (((forget₂ (ModuleCat.{u} k) AddCommGrpCat.{u}).mapHomologicalComplex (.up ℤ)).map g) s
        (((M.sc s).mapHomologyIso (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})).inv x)) := by
  let V := forget₂ (ModuleCat.{u} k) AddCommGrpCat.{u}
  let T := ModuleCat.restrictScalars φ
  let T' := ModuleCat.restrictScalars ψ
  let a := (M.sc s).mapHomologyIso T
  let b := (N.sc s).mapHomologyIso T'
  let A := ((M.sc s).map T).mapHomologyIso V
  let B := ((N.sc s).map T').mapHomologyIso V
  let f := (HomologicalComplex.shortComplexFunctor _ (.up ℤ) s).map g
  have ha := restrictScalars_mapHomologyIso φ (M.sc s)
  have hb := restrictScalars_mapHomologyIso ψ (N.sc s)
  have h₁ : A.hom (((M.sc s).mapHomologyIso
      (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})).inv x) = a.inv x := by
    apply (ConcreteCategory.bijective_of_isIso a.hom).1
    change (A.hom ≫ V.map a.hom) (((M.sc s).mapHomologyIso
      (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})).inv x) = (a.inv ≫ a.hom) x
    rw [show A.hom ≫ V.map a.hom = _ from ha, Iso.inv_hom_id]
    exact ConcreteCategory.congr_hom ((M.sc s).mapHomologyIso
      (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})).inv_hom_id x
  have hn := ShortComplex.mapHomologyIso_hom_naturality f V
  have h₂ := ConcreteCategory.congr_hom hn
    (((M.sc s).mapHomologyIso (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})).inv x)
  change B.hom (HomologicalComplex.homologyMap ((V.mapHomologicalComplex (.up ℤ)).map g) s _) =
    HomologicalComplex.homologyMap g s (A.hom _) at h₂
  rw [h₁] at h₂
  rw [← h₂]
  let y := HomologicalComplex.homologyMap ((V.mapHomologicalComplex (.up ℤ)).map g) s
      (((M.sc s).mapHomologyIso (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})).inv x)
  exact ConcreteCategory.congr_hom hb y
/-- The termwise adjunction gives the same class after applying scalar-linear
derived sections as it gives on the underlying additive hypercohomology. -/
private theorem homAdjunctionOnSections_represents (G : HomAdjunction F C L)
    (p : P ⟶ Spec (CommRingCat.of k)) (hC : HasCanonicalBaseComparison C p)
    (B : BoundedComplex Z) (e : letI := A.exactPush; sectionsPushIsoType i p)
    (he : letI := A.exactPush; OnComplex i p e) (s : ℤ)
    (x : (baseHypercohomology p ⊤ s).obj (rHomModel D (pushBounded i B) I)) :
    let V := homModel S B (asInjective L)
    let T := baseScalars (i ≫ p) (⊤ : Z.Opens)
    let N := (moduleSections (⊤ : Z.Opens)).obj V.obj
    letI : T.Additive := by unfold T baseScalars; infer_instance
    letI : PreservesFiniteLimits T := by unfold T baseScalars; infer_instance
    letI : PreservesFiniteColimits T := by unfold T baseScalars; infer_instance
    letI : (globalSections p).Additive := by unfold globalSections baseScalars; infer_instance
    letI : (globalSections (i ≫ p)).Additive := by unfold globalSections baseScalars; infer_instance
    ∃ t : N.homology s,
      (DerivedCategory.homologyFunctor (ModuleCat.{u} (CommRingCat.of k)) s).map
        (homAdjunctionOnSections G p B e).hom x =
        (sectionHomologyUnit (globalSections (i ≫ p)) V s ≫
          (baseHypercohomology (i ≫ p) ⊤ s).map ((D.model Z).inv.app (op B, asInjective L)))
          (((N.sc s).mapHomologyIso T).inv t) ∧
      (G.hyperIso B s).hom ((C.baseIso p ⊤ s).hom.app (rHomModel D (pushBounded i B) I) x) =
        modelSectionMap D ⊤ B (asInjective L) s t := by
  let V := homModel S B (asInjective L)
  let W := homModel S (pushBounded i B) I
  let N := (moduleSections (⊤ : Z.Opens)).obj V.obj
  let M := (moduleSections (⊤ : P.Opens)).obj W.obj
  let T := baseScalars (i ≫ p) (⊤ : Z.Opens)
  let T' := baseScalars p (⊤ : P.Opens)
  letI : T.Additive := by unfold T baseScalars; infer_instance
  letI : PreservesFiniteLimits T := by unfold T baseScalars; infer_instance
  letI : PreservesFiniteColimits T := by unfold T baseScalars; infer_instance
  letI : T'.Additive := by unfold T' baseScalars; infer_instance
  letI : PreservesFiniteLimits T' := by unfold T' baseScalars; infer_instance
  letI : PreservesFiniteColimits T' := by unfold T' baseScalars; infer_instance
  letI : (globalSections p).Additive := by unfold globalSections baseScalars; infer_instance
  letI : (globalSections (i ≫ p)).Additive := by unfold globalSections baseScalars; infer_instance
  let a := (M.sc s).mapHomologyIso T'
  let b := (N.sc s).mapHomologyIso T
  let x₀ := (C.baseIso p ⊤ s).hom.app (rHomModel D (pushBounded i B) I) x
  letI := C.computesOnModel (⊤ : P.Opens) (pushBounded i B) I s
  have surj := (ConcreteCategory.bijective_of_isIso
    (modelSectionMap D (⊤ : P.Opens) (pushBounded i B) I s)).2
  obtain ⟨t₀, ht₀⟩ := surj x₀
  have hx : (sectionHomologyUnit (globalSections p) W s ≫
      (baseHypercohomology p ⊤ s).map ((D.model P).inv.app (op (pushBounded i B), I)))
      (a.inv t₀) = x := by
    apply (ConcreteCategory.bijective_of_isIso
      ((C.baseIso p ⊤ s).hom.app (rHomModel D (pushBounded i B) I))).1
    have h := canonicalBaseComparison_onModel p C hC (pushBounded i B) I s
    have h' := ConcreteCategory.congr_hom h (a.inv t₀)
    change _ = (a.inv ≫ a.hom ≫ T'.map (modelSectionMap D ⊤ (pushBounded i B) I s)) t₀ at h'
    rw [Iso.inv_hom_id_assoc] at h'
    change _ = modelSectionMap D ⊤ (pushBounded i B) I s t₀ at h'
    exact h'.trans ht₀
  obtain ⟨δ, hδ, hw⟩ := G.hyperOnModel B s
  let g := ((globalSections p).mapHomologicalComplex (.up ℤ)).map (G.complexIso B).hom ≫
    ((sectionsCompIso i p).hom.mapCochainComplexPlus.app V).hom
  let f := ((underlyingSections (⊤ : P.Opens)).map (G.complexIso B).hom ≫ δ.hom)
  let U := forget₂ (ModuleCat.{u} (CommRingCat.of k)) AddCommGrpCat.{u}
  have hg : (U.mapHomologicalComplex (.up ℤ)).map g = f := by
    ext j z
    change (((sectionsCompIso i p).hom.mapCochainComplexPlus.app V).hom.f j) _ = δ.hom.f j _
    exact closedSections_model_cochain i p V δ hδ j _
  let t := b.hom (HomologicalComplex.homologyMap g s (a.inv t₀))
  refine ⟨t, ?_, ?_⟩
  · have h := ConcreteCategory.congr_hom (homAdjunctionOnSections_onModel G p B e he s) (a.inv t₀)
    change (DerivedCategory.homologyFunctor (ModuleCat.{u} (CommRingCat.of k)) s).map
      (homAdjunctionOnSections G p B e).hom
        ((sectionHomologyUnit (globalSections p) W s ≫
          (baseHypercohomology p ⊤ s).map ((D.model P).inv.app (op (pushBounded i B), I))) (a.inv t₀)) =
      (sectionHomologyUnit (globalSections (i ≫ p)) V s ≫
        (baseHypercohomology (i ≫ p) ⊤ s).map ((D.model Z).inv.app (op B, asInjective L)))
        (HomologicalComplex.homologyMap g s (a.inv t₀)) at h
    rw [hx] at h
    rw [show b.inv t = HomologicalComplex.homologyMap g s (a.inv t₀) from ?_]
    · exact h
    · change (b.hom ≫ b.inv) _ = _
      rw [Iso.hom_inv_id]
      rfl
  · have h := hw t₀
    change (G.hyperIso B s).hom (modelSectionMap D ⊤ (pushBounded i B) I s t₀) =
      modelSectionMap D ⊤ B (asInjective L) s _ at h
    rw [ht₀] at h
    refine h.trans (congrArg (modelSectionMap D ⊤ B (asInjective L) s) ?_)
    have hgf := homologyMap_forgetScalars (M := M) (N := N)
      ((Scheme.ΓSpecIso _).inv ≫ p.appLE ⊤ ⊤ le_top).hom
      ((Scheme.ΓSpecIso _).inv ≫ (i ≫ p).appLE ⊤ ⊤ le_top).hom s g t₀
    rw [hg] at hgf
    exact hgf.symm

end ModelComparison

/-- The homology shift sequence on bounded-below objects is induced by the inclusion. -/
private theorem shiftMap_inclusion {W : Type*} [Category* W] [Abelian W]
    {K L : DerivedCategory.Plus W} {s : ℤ} (f : ShiftedHom K L s)
    (r t : ℤ) (h : s + r = t) :
    (DerivedCategory.homologyFunctor W 0).shiftMap (f.map DerivedCategory.Plus.ι) r t h =
      (DerivedCategory.Plus.homologyFunctor W 0).shiftMap f r t h := by
  simp [Functor.shiftMap, ShiftedHom.map, DerivedCategory.Plus.homologyFunctor,
    Functor.shiftIso]
  let H := DerivedCategory.homologyFunctor W
  let j := DerivedCategory.Plus.ι (C := W)
  let v := (H r).map ((j.commShiftIso s).hom.app L) ≫ ((H 0).shiftIso s r t h).hom.app L.obj
  change (H r).map f.hom ≫ v = (H r).map f.hom ≫ 𝟙 _ ≫ v
  rw [Category.id_comp]

/-- The unit into derived sections commutes with reindexing along a shifted chain map. -/
private theorem sectionHomologyUnit_shifted {V W : Type*} [Category* V] [Abelian V] [EnoughInjectives V]
    [Category* W] [Abelian W] (F : V ⥤ W) [F.Additive] {K L : CochainComplex.Plus V}
    {s : ℤ} (f : ShiftedHom K L s) (r t : ℤ) (h : s + r = t) :
    let T := HomologicalComplex.homologyFunctor W (.up ℤ) 0
    let B := DerivedCategory.Plus.homologyFunctor W 0
    let R := F.rightDerivedFunctorPlus
    let a := f.map (CochainComplex.Plus.ι V)
    sectionHomologyUnit F K r ≫ B.shiftMap ((f.map DerivedCategory.Plus.Q).map R) r t h =
      T.shiftMap (a.map (F.mapHomologicalComplex (.up ℤ))) r t h ≫ sectionHomologyUnit F L t := by
  let Q := DerivedCategory.Plus.Q (C := V)
  let P := F.mapCochainComplexPlus
  let R := F.rightDerivedFunctorPlus
  let U := F.rightDerivedFunctorPlusUnit
  let B := DerivedCategory.Plus.homologyFunctor W
  let T := HomologicalComplex.homologyFunctor W (.up ℤ) 0
  let c := DerivedCategory.homologyFunctorFactors W
  let a := f.map (CochainComplex.Plus.ι V)
  have hn := ShiftedHom.map_naturality f U
  rw [ShiftedHom.comp_mk₀, ShiftedHom.mk₀_comp] at hn
  rw [ShiftedHom.comp_map, ShiftedHom.comp_map] at hn
  have hm := congrArg (fun g => (B 0).shiftMap g r t h) hn
  rw [Functor.shiftMap_comp, Functor.shiftMap_comp'] at hm
  change (B 0).shiftMap ((f.map P).map (DerivedCategory.Plus.Q (C := W))) r t h ≫ (B t).map (U.app L) =
    (B r).map (U.app K) ≫ (B 0).shiftMap ((f.map Q).map R) r t h at hm
  simp only [sectionHomologyUnit, Category.assoc]
  rw [← hm]
  let j := CochainComplex.Plus.ι W
  let j₀ := DerivedCategory.Plus.ι (C := W)
  let q := DerivedCategory.Plus.Q (C := W)
  let q₀ := DerivedCategory.Q (C := W)
  have hnP := ShiftedHom.map_naturality f F.mapCochainComplexPlusCompι.hom
  rw [ShiftedHom.comp_mk₀, ShiftedHom.mk₀_comp, ShiftedHom.comp_map, ShiftedHom.comp_map] at hnP
  change (f.map P).map j ≫ (shiftFunctor _ s).map (𝟙 (j.obj (P.obj L))) =
    𝟙 (j.obj (P.obj K)) ≫ a.map (F.mapHomologicalComplex (.up ℤ)) at hnP
  have hiP : (shiftFunctor (CochainComplex W ℤ) s).map (𝟙 (j.obj (P.obj L))) = 𝟙 _ :=
    (shiftFunctor (CochainComplex W ℤ) s).map_id _
  erw [hiP, Category.comp_id, Category.id_comp] at hnP
  have hnQ := ShiftedHom.map_naturality (f.map P) (DerivedCategory.Plus.QCompιIso W).hom
  rw [ShiftedHom.comp_mk₀, ShiftedHom.mk₀_comp, ShiftedHom.comp_map, ShiftedHom.comp_map] at hnQ
  change ((f.map P).map q).map j₀ ≫ (shiftFunctor _ s).map (𝟙 (q₀.obj (P.obj L).obj)) =
    𝟙 (q₀.obj (P.obj K).obj) ≫ ((f.map P).map j).map q₀ at hnQ
  have hiQ : (shiftFunctor (DerivedCategory W) s).map (𝟙 (q₀.obj (P.obj L).obj)) = 𝟙 _ :=
    (shiftFunctor (DerivedCategory W) s).map_id _
  erw [hiQ, Category.comp_id, Category.id_comp, hnP] at hnQ
  have hh := DerivedCategory.shiftMap_homologyFunctor_map_Q
    (a.map (F.mapHomologicalComplex (.up ℤ))) r t h
  rw [← hnQ] at hh
  rw [shiftMap_inclusion] at hh
  rw [hh]
  erw [Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id_app_assoc]
/-- Exact coefficient change commutes with the degree identification of shifted section complexes. -/
private theorem mapHomologyIso_shift {V W : Type*} [Category* V] [Abelian V]
    [Category* W] [Abelian W] (T : V ⥤ W) [T.Additive] [PreservesFiniteLimits T]
    [PreservesFiniteColimits T] {K L : CochainComplex V ℤ}
    {s : ℤ} (g : ShiftedHom K L s) (r t : ℤ) (h : s + r = t) :
    let A := HomologicalComplex.homologyFunctor V (.up ℤ) 0
    let B := HomologicalComplex.homologyFunctor W (.up ℤ) 0
    B.shiftMap (g.map (T.mapHomologicalComplex (.up ℤ))) r t h ≫ ((L.sc t).mapHomologyIso T).hom =
      ((K.sc r).mapHomologyIso T).hom ≫ T.map (A.shiftMap g r t h) := by
  let T₀ := T.mapHomologicalComplex (.up ℤ)
  let A := HomologicalComplex.homologyFunctor V (.up ℤ) 0
  let B := HomologicalComplex.homologyFunctor W (.up ℤ) 0
  let u := (HomologicalComplex.shortComplexFunctor V (.up ℤ) r).map g
  let v := (CochainComplex.shiftShortComplexFunctorIso V s r t h).hom.app L
  let v' := (CochainComplex.shiftShortComplexFunctorIso W s r t h).hom.app (T₀.obj L)
  let e := (HomologicalComplex.shortComplexFunctor W (.up ℤ) r).map ((T₀.commShiftIso s).hom.app L)
  have hv : e ≫ v' = T.mapShortComplex.map v := by
    ext <;> simp [e, v', v, T₀, CochainComplex.shiftShortComplexFunctorIso,
      CochainComplex.shiftShortComplexFunctor', CochainComplex.shiftEval,
      HomologicalComplex.XIsoOfEq, eqToHom_map]
  have hn := ShortComplex.mapHomologyIso_hom_naturality (u ≫ v) T
  dsimp only
  change (HomologicalComplex.homologyMap (T₀.map g ≫ (T₀.commShiftIso s).hom.app L) r ≫
      (CochainComplex.ShiftSequence.shiftIso W s r t h).hom.app (T₀.obj L)) ≫ _ =
    _ ≫ T.map (HomologicalComplex.homologyMap g r ≫
      (CochainComplex.ShiftSequence.shiftIso V s r t h).hom.app L)
  rw [HomologicalComplex.homologyMap_comp, CochainComplex.ShiftSequence.shiftIso_hom_app,
    CochainComplex.ShiftSequence.shiftIso_hom_app]
  simp only [Category.assoc]
  change ShortComplex.homologyMap (T.mapShortComplex.map u) ≫ ShortComplex.homologyMap e ≫
      ShortComplex.homologyMap v' ≫ _ = _ ≫ T.map (ShortComplex.homologyMap u ≫ ShortComplex.homologyMap v)
  rw [← reassoc_of% (ShortComplex.homologyMap_comp e v'), hv,
    ← reassoc_of% (ShortComplex.homologyMap_comp _ _), ← T.mapShortComplex.map_comp,
    ← ShortComplex.homologyMap_comp]
  exact hn

section ScalarShift

variable {k : Type u} [Field k] {X : Scheme.{u}}
variable {H : InternalMaps.{u}} {S : SignedModel H} {D : DerivedModel H S}
variable (p : X ⟶ Spec (CommRingCat.of k)) (C : SectionsComparison D)

private theorem canonicalBaseComparison_shift_onComplex
    (hC : HasCanonicalBaseComparison C p) {K L : CochainComplex.Plus X.Modules}
    {s : ℤ} (f : ShiftedHom K L s) (r t : ℤ) (h : s + r = t) :
    let T := baseScalars p (⊤ : X.Opens)
    let F := sections (⊤ : X.Opens)
    let R := globalSections p
    letI : R.Additive := by unfold R globalSections baseScalars; infer_instance
    let B := DerivedCategory.Plus.homologyFunctor (ModuleCat.{u} (CommRingCat.of k)) 0
    let A := DerivedCategory.Plus.homologyFunctor (ModuleCat.{u} Γ(X, ⊤)) 0
    let Q := DerivedCategory.Plus.Q (C := X.Modules)
    sectionHomologyUnit R K r ≫ B.shiftMap ((f.map Q).map R.rightDerivedFunctorPlus) r t h ≫
        (C.baseIso p ⊤ t).hom.app (Q.obj L) =
      sectionHomologyUnit R K r ≫ (C.baseIso p ⊤ r).hom.app (Q.obj K) ≫
        T.map (A.shiftMap ((f.map Q).map F.rightDerivedFunctorPlus) r t h) := by
  let T := baseScalars p (⊤ : X.Opens)
  letI : T.Additive := by unfold T baseScalars; infer_instance
  letI : PreservesFiniteLimits T := by unfold T baseScalars; infer_instance
  letI : PreservesFiniteColimits T := by unfold T baseScalars; infer_instance
  let F := sections (⊤ : X.Opens)
  let R := globalSections p
  letI : R.Additive := by unfold R globalSections baseScalars; infer_instance
  let B := DerivedCategory.Plus.homologyFunctor (ModuleCat.{u} (CommRingCat.of k)) 0
  let A := DerivedCategory.Plus.homologyFunctor (ModuleCat.{u} Γ(X, ⊤)) 0
  let Q := DerivedCategory.Plus.Q (C := X.Modules)
  let K₀ := (moduleSections (⊤ : X.Opens)).obj K.obj
  let L₀ := (moduleSections (⊤ : X.Opens)).obj L.obj
  let g := (f.map (CochainComplex.Plus.ι X.Modules)).map (F.mapHomologicalComplex (.up ℤ))
  let g' := (f.map (CochainComplex.Plus.ι X.Modules)).map (R.mapHomologicalComplex (.up ℤ))
  let A₀ := HomologicalComplex.homologyFunctor (ModuleCat.{u} Γ(X, ⊤)) (.up ℤ) 0
  let B₀ := HomologicalComplex.homologyFunctor (ModuleCat.{u} (CommRingCat.of k)) (.up ℤ) 0
  have hA := sectionHomologyUnit_shifted F f r t h
  have hB := sectionHomologyUnit_shifted R f r t h
  have hK := canonicalBaseComparison_onComplex p C hC K r
  have hL := canonicalBaseComparison_onComplex p C hC L t
  have hh := mapHomologyIso_shift T g r t h
  have hg : g.map (T.mapHomologicalComplex (.up ℤ)) = g' := by
    dsimp only [g, g']
    rw [← ShiftedHom.comp_map]
    rfl
  rw [hg] at hh
  change _ ≫ B.shiftMap ((f.map Q).map R.rightDerivedFunctorPlus) r t h ≫ _ =
    _ ≫ _ ≫ T.map (A.shiftMap ((f.map Q).map F.rightDerivedFunctorPlus) r t h)
  change B₀.shiftMap g' r t h ≫ ((L₀.sc t).mapHomologyIso T).hom =
    ((K₀.sc r).mapHomologyIso T).hom ≫ T.map (A₀.shiftMap g r t h) at hh
  rw [← Category.assoc, hB, Category.assoc, hL]
  erw [reassoc_of% hh]
  rw [← T.map_comp, ← hA, T.map_comp, ← reassoc_of% hK]

end ScalarShift

/-- Shift on homology after applying a functor that commutes with shifts. -/
private def homologyAfterShift {V W Y : Type*} [Category* V] [Category* W] [Category* Y]
    [HasShift V ℤ] [HasShift W ℤ] (F : V ⥤ W) [F.CommShift ℤ]
    (H : W ⥤ Y) [H.ShiftSequence ℤ] (s r t : ℤ) (h : s + r = t) :
    shiftFunctor V s ⋙ F ⋙ H.shift r ≅ F ⋙ H.shift t :=
  NatIso.ofComponents (fun M => (H.shift r).mapIso ((F.commShiftIso s).app M) ≪≫
    (H.shiftIso s r t h).app (F.obj M)) (by
    intro M N f
    simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Functor.comp_map, Category.assoc]
    rw [← (H.shift r).map_comp_assoc, F.commShiftIso_hom_naturality, (H.shift r).map_comp_assoc,
      H.shiftIso_hom_naturality])

open private complex_model_comparison from
  MathGenome.Internal.AdvancedHomologicalAlgebra.AdvancedHomologicalAlgebra.TotalRightDerivedFunctor

section ScalarShift

variable {k : Type u} [Field k] {X : Scheme.{u}}
variable {H : InternalMaps.{u}} {S : SignedModel H} {D : DerivedModel H S}
variable (p : X ⟶ Spec (CommRingCat.of k)) (C : SectionsComparison D)

set_option maxHeartbeats 1100000 in
private theorem canonicalBaseComparison_shift
    (hC : HasCanonicalBaseComparison C p) (s r t : ℤ) (h : s + r = t)
    (M : DerivedCategory.Plus X.Modules) :
    let T := baseScalars p (⊤ : X.Opens)
    let F := sections (⊤ : X.Opens)
    let R := globalSections p
    letI : R.Additive := by unfold R globalSections baseScalars; infer_instance
    let B := DerivedCategory.Plus.homologyFunctor (ModuleCat.{u} (CommRingCat.of k)) 0
    let A := DerivedCategory.Plus.homologyFunctor (ModuleCat.{u} Γ(X, ⊤)) 0
    (homologyAfterShift R.rightDerivedFunctorPlus B s r t h).hom.app M ≫
        (C.baseIso p ⊤ t).hom.app M =
      (C.baseIso p ⊤ r).hom.app (M⟦s⟧) ≫
        T.map ((homologyAfterShift F.rightDerivedFunctorPlus A s r t h).hom.app M) := by
  let T := baseScalars p (⊤ : X.Opens)
  let F := sections (⊤ : X.Opens)
  let R := globalSections p
  letI : R.Additive := by unfold R globalSections baseScalars; infer_instance
  let B := DerivedCategory.Plus.homologyFunctor (ModuleCat.{u} (CommRingCat.of k)) 0
  let A := DerivedCategory.Plus.homologyFunctor (ModuleCat.{u} Γ(X, ⊤)) 0
  let R₁ := R.rightDerivedFunctorPlus
  let F₁ := F.rightDerivedFunctorPlus
  let Q := DerivedCategory.Plus.Q (C := X.Modules)
  let U := homologyAfterShift R₁ B s r t h
  let V := homologyAfterShift F₁ A s r t h
  let α := U.hom ≫ (C.baseIso p ⊤ t).hom
  let β := whiskerLeft (shiftFunctor _ s) (C.baseIso p ⊤ r).hom ≫ whiskerRight V.hom T
  change α.app M = β.app M
  obtain ⟨a, L₀, hL, hb, ⟨e₀⟩⟩ :=
    AdvancedHomologicalAlgebra.InjectiveComplexReplacement.plusRepresentative X.Modules M
  let L : CochainComplex.Plus X.Modules := ⟨L₀, a, hb⟩
  let e : M ≅ Q.obj L := DerivedCategory.Plus.ι.preimageIso e₀
  apply (cancel_mono ((F₁ ⋙ A.shift t ⋙ T).map e.hom)).1
  change α.app M ≫ _ = β.app M ≫ _
  have hα := α.naturality e.hom
  have hβ := β.naturality e.hom
  let w := (shiftFunctor (DerivedCategory.Plus X.Modules) s ⋙ R₁ ⋙ B.shift r).map e.hom
  change w ≫ α.app (Q.obj L) = α.app M ≫ (F₁ ⋙ A.shift t ⋙ T).map e.hom at hα
  change w ≫ β.app (Q.obj L) = β.app M ≫ (F₁ ⋙ A.shift t ⋙ T).map e.hom at hβ
  rw [← hα, ← hβ]
  congr 1
  let K := L⟦s⟧
  let f : ShiftedHom K L s := 𝟙 K
  have hK (j : ℤ) : Injective (K.obj.X j) := by
    let e := ((CochainComplex.Plus.ι X.Modules).commShiftIso s).app L
    let c := (HomologicalComplex.eval X.Modules (.up ℤ) j).mapIso e ≪≫
      L₀.shiftFunctorObjXIso s j (j + s) rfl
    exact Injective.of_iso c.symm (hL (j + s))
  let u := sectionHomologyUnit R K r
  letI : IsIso (R.rightDerivedFunctorPlusUnit.app K) := complex_model_comparison R K hK
  letI : IsIso u := by
    change IsIso (((DerivedCategory.homologyFunctorFactors _ r).app
      (R.mapCochainComplexPlus.obj K).obj).inv ≫
      (DerivedCategory.Plus.homologyFunctor _ r).map (R.rightDerivedFunctorPlusUnit.app K))
    infer_instance
  let δ := (Q.commShiftIso s).hom.app L
  let v := u ≫ (R₁ ⋙ B.shift r).map δ
  letI : IsIso v := inferInstanceAs (IsIso (u ≫ (R₁ ⋙ B.shift r).map δ))
  apply (cancel_epi v).1
  change v ≫ U.hom.app (Q.obj L) ≫ _ =
    v ≫ (C.baseIso p ⊤ r).hom.app _ ≫ T.map (V.hom.app (Q.obj L))
  have hf : f.map Q = δ := by simp [f, δ, ShiftedHom.map]
  have hB :
      (R₁ ⋙ B.shift r).map δ ≫ U.hom.app (Q.obj L) =
      B.shiftMap ((f.map Q).map R₁) r t h := by
    rw [hf]
    simp only [U, homologyAfterShift, NatIso.ofComponents_hom_app, Iso.trans_hom,
      Iso.app_hom, Functor.mapIso_hom, Functor.comp_map, ShiftedHom.map, Functor.shiftMap,
      Category.assoc, Functor.map_comp]
  have hA :
      (F₁ ⋙ A.shift r).map δ ≫ V.hom.app (Q.obj L) =
      A.shiftMap ((f.map Q).map F₁) r t h := by
    rw [hf]
    simp only [V, homologyAfterShift, NatIso.ofComponents_hom_app, Iso.trans_hom,
      Iso.app_hom, Functor.mapIso_hom, Functor.comp_map, ShiftedHom.map, Functor.shiftMap,
      Category.assoc, Functor.map_comp]
  have hn := (C.baseIso p ⊤ r).hom.naturality δ
  change (R₁ ⋙ B.shift r).map δ ≫ (C.baseIso p ⊤ r).hom.app _ =
    (C.baseIso p ⊤ r).hom.app _ ≫ T.map ((F₁ ⋙ A.shift r).map δ) at hn
  simp only [v, Category.assoc]
  erw [reassoc_of% hB, reassoc_of% hn, ← T.map_comp, hA]
  exact canonicalBaseComparison_shift_onComplex p C hC f r t h

end ScalarShift

section ScalarTransport

variable {k : Type u} [Field k] {X : Scheme.{u}}
variable {H : InternalMaps.{u}} {S : SignedModel H} {D : DerivedModel H S}

private theorem scalarShiftMap_comparison
    (p : X ⟶ Spec (CommRingCat.of k)) (C : SectionsComparison D)
    (hC : HasCanonicalBaseComparison C p)
    {M N : DerivedCategory.Plus X.Modules} {s : ℤ} (a : ShiftedHom N M s) (r : ℤ) :
    let A := DerivedCategory.Plus.homologyFunctor (ModuleCat.{u} Γ(X, ⊤)) 0
    let F := (sections (⊤ : X.Opens)).rightDerivedFunctorPlus
    let T := baseScalars p (⊤ : X.Opens)
    (HScalar (CommRingCat.of k) 0).shiftMap (a.map (baseSections p)) r (s + r) rfl ≫
      (C.baseIso p ⊤ (s + r)).hom.app M =
    (C.baseIso p ⊤ r).hom.app N ≫ T.map (A.shiftMap (a.map F) r (s + r) rfl) := by
  let P₀ := globalSections p
  letI : P₀.Additive := by unfold P₀ globalSections baseScalars; infer_instance
  let R := P₀.rightDerivedFunctorPlus
  letI : R.CommShift ℤ := inferInstanceAs (P₀.rightDerivedFunctorPlus.CommShift ℤ)
  let R₀ := DerivedCategory.Plus.homologyFunctor (ModuleCat.{u} (CommRingCat.of k)) 0
  let A := DerivedCategory.Plus.homologyFunctor (ModuleCat.{u} Γ(X, ⊤)) 0
  let F := (sections (⊤ : X.Opens)).rightDerivedFunctorPlus
  letI : F.CommShift ℤ := inferInstanceAs (((sections (⊤ : X.Opens)).rightDerivedFunctorPlus).CommShift ℤ)
  let T := baseScalars p (⊤ : X.Opens)
  have h := canonicalBaseComparison_shift p C hC s r (s + r) rfl M
  rw [ShiftedHom.comp_map, shiftMap_inclusion]
  change R₀.shiftMap (a.map R) r (s + r) rfl ≫ (C.baseIso p ⊤ (s + r)).hom.app M =
    (C.baseIso p ⊤ r).hom.app N ≫ T.map (A.shiftMap (a.map F) r (s + r) rfl)
  have hn : (R ⋙ R₀.shift r).map a ≫ (C.baseIso p ⊤ r).hom.app (M⟦s⟧) =
      (C.baseIso p ⊤ r).hom.app N ≫ T.map ((F ⋙ A.shift r).map a) :=
    (C.baseIso p ⊤ r).hom.naturality a
  have hr : R₀.shiftMap (a.map R) r (s + r) rfl =
      (R ⋙ R₀.shift r).map a ≫ (homologyAfterShift R R₀ s r (s + r) rfl).hom.app M := by
    simp only [Functor.shiftMap, ShiftedHom.map, homologyAfterShift, NatIso.ofComponents_hom_app,
      Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Functor.comp_map, Functor.map_comp, Category.assoc]
  have ha : A.shiftMap (a.map F) r (s + r) rfl =
      (F ⋙ A.shift r).map a ≫ (homologyAfterShift F A s r (s + r) rfl).hom.app M := by
    simp only [Functor.shiftMap, ShiftedHom.map, homologyAfterShift, NatIso.ofComponents_hom_app,
      Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Functor.comp_map, Functor.map_comp, Category.assoc]
  rw [hr, ha, Category.assoc, h]
  erw [reassoc_of% hn, ← T.map_comp]
  rfl

end ScalarTransport

/-- The shifted ambient class has a single signed-model representative whose
two images are the scalar closed-sections class and the additive Hom class. -/
theorem ambientTransport_conditional : ambientTransportType.{u} := by
  intro k _ Z P i p A H F S D C I L G n ρ _ hC
  dsimp only
  letI := A.exactPush
  intro e he E r
  let B := (singleBounded Z 0).obj E
  let M := rHomModel D (pushBounded i B) I
  let V := homInSecond D (pushedSource i E)
  letI : V.CommShift ℤ := D.secondShift (pushedSource i E)
  let ρ₀ := shiftedAugmentation (p := p) (n := n) (asIso (DerivedCategory.Q.map ρ))
  let a : ShiftedHom (V.obj ((stalk P).obj (ωP p n)⟦(n : ℤ)⟧)) M (n : ℤ) :=
    V.map ρ₀.hom ≫ (V.commShiftIso (n : ℤ)).hom.app ((injectiveQ P).obj I)
  let s := (n : ℤ) + r
  intro x
  let xP := (HScalar (CommRingCat.of k) 0).shiftMap (a.map (baseSections p)) r s rfl x
  let A₀ := DerivedCategory.Plus.homologyFunctor (ModuleCat.{u} Γ(P, ⊤)) 0
  let F₀ := (sections (⊤ : P.Opens)).rightDerivedFunctorPlus
  letI : F₀.CommShift ℤ := inferInstanceAs (((sections (⊤ : P.Opens)).rightDerivedFunctorPlus).CommShift ℤ)
  have hm : A₀.shiftMap (a.map F₀) r s rfl =
      (hypercohomology ⊤ r).map a ≫ (hypercohomologyShift ⊤ M n r).hom := by
    simp only [Functor.shiftMap, ShiftedHom.map, hypercohomologyShift, Iso.trans_hom,
      Iso.app_hom, Functor.mapIso_hom, Functor.comp_map, Functor.map_comp, Category.assoc]
    rfl
  have h := scalarShiftMap_comparison p C hC a r
  dsimp only at h
  erw [hm] at h
  have hx : (C.baseIso p ⊤ s).hom.app M xP =
      unshiftAmbientClass p C (pushedSource i E) n r ρ₀ x :=
    ConcreteCategory.congr_hom h x
  obtain ⟨t, ht, ht'⟩ := homAdjunctionOnSections_represents G p hC B e he s xP
  rw [hx] at ht'
  exact ⟨t, ht, ht'⟩

end SchemeFoundations.RegularEmbeddingAmbientClassTransport

universe v8_closure_d361e288dd6a79df_u0
theorem _root_.«SchemeFoundations».«RegularEmbeddingAmbientClassTransport».«ambientTransport» : _root_.«Specs».«SchemeFoundations».«RegularEmbeddingAmbientClassTransport».«ambientTransportType».{v8_closure_d361e288dd6a79df_u0} :=
  @_root_.«SchemeFoundations».«RegularEmbeddingAmbientClassTransport».«ambientTransport_conditional».{v8_closure_d361e288dd6a79df_u0}
