import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.CoherentBaseChange
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FlatHigherImageBaseChange
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperPerfectCohomologyModel
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.PerfectComplexFiberDimensions
import Batteries.Tactic.OpenPrivate

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomologicalComplex
open Specs.SchemeFoundations.CoherentBaseChange
open Specs.SchemeFoundations.DerivedSchemeSections (baseCohomologyValue higherDirectImageValue)
open Specs.SchemeFoundations.HigherImageBaseChangeMap
open Specs.SchemeFoundations.ProperPerfectCohomologyModel
open Specs.SchemeFoundations.AffineCoverCohomology (sectionCohomologyIso)
open LinearAlgebraicGroups.Specs.OrderedCechComparison (sectionsFunctor)
open AdvancedHomologicalAlgebra.CechToCohomology (natRightDerivedIso)
open SchemeFoundations.PerfectComplex

universe u

namespace SchemeFoundations.CoherentBaseChange

attribute [local instance] HasDerivedCategory.standard

local notation "Ch" => Functor.mapHomologicalComplex

set_option linter.style.haveILetI false

set_option backward.isDefEq.respectTransparency false

variable {A B C : CommRingCat.{u}} {X : Scheme.{u}}

theorem flatBaseChange : flatBaseChangeType.{u} :=
  FlatHigherImageBaseChange.flatBaseChange

private def cohomologyIsoOfCech (p : X ⟶ Spec A) (F : X.Modules)
    {J : Type u} [LinearOrder J] {U : J → X.Opens}
    (r : CechModelIso p U F) (q : ℕ) :
    (groundCech p U F).obj.homology (q : ℤ) ≅ (baseCohomologyValue p ⊤ q).obj F :=
  (localizedHomology (ModuleCat.{u} A) (q : ℤ)).symm.app (groundCech p U F) ≪≫
    (DerivedCategory.Plus.homologyFunctor _ (q : ℤ)).mapIso r ≪≫
    (natRightDerivedIso (sectionsFunctor (Over.mk p)) q).app F ≪≫
    (sectionCohomologyIso p q).app F

private def cohomologyIsoOfTensor (p : X ⟶ Spec A) (F : X.Modules)
    {J : Type u} [LinearOrder J] {U : J → X.Opens}
    {K : Cochain (↑A)} {f : K ⟶ (groundCech p U F).obj} {φ : A ⟶ B}
    (T : BaseExtension p φ) (r : CechModelIso T.structureMap (T.cover U) (T.coefficient F))
    (c : (extendComplex φ).obj (groundCech p U F).obj ≅
      (groundCech T.structureMap (T.cover U) (T.coefficient F)).obj)
    (hf : QuasiIso ((extendComplex φ).map f)) (q : ℕ) :
    (baseChange φ.hom K).homology (q : ℤ) ≅
      (baseCohomologyValue T.structureMap ⊤ q).obj (T.coefficient F) := by
  letI := hf
  exact asIso (homologyMap ((extendComplex φ).map f) (q : ℤ)) ≪≫
    (homologyFunctor _ _ (q : ℤ)).mapIso c ≪≫ cohomologyIsoOfCech _ _ r q

private theorem properModelAndSemicontinuity :
    ∀ {A : CommRingCat.{u}} [IsNoetherianRing A] {X : Scheme.{u}}
      (p : X ⟶ Spec A) [IsProper p] (F : X.Modules),
      Specs.SchemeFoundations.CoherentModules.IsCoherent F → RelativelyFlat p F →
      ∃ K : Cochain (↑A), BoundedFiniteProjective K ∧ HasPerfectModel p F K ∧
        (∀ {B : CommRingCat.{u}} {φ : A ⟶ B} (T : BaseExtension p φ) (q : ℕ),
          Nonempty ((baseChange φ.hom K).homology (q : ℤ) ≅
            (baseCohomologyValue T.structureMap ⊤ q).obj (T.coefficient F))) ∧
        (∀ q : ℕ, UpperSemicontinuous
          (fun s : PrimeSpectrum A => Module.finrank s.asIdeal.ResidueField
            (fiberCohomology p F q s))) := by
  intro A _ X p _ F hF hFlat
  obtain ⟨k, U, hU, hAff, K, f, hBound, hProj, hf, ht, r, s, c, hc, hn⟩ :=
    ProperPerfectCohomologyModel.perfectCohomologyModel p F hF hFlat
  have hK : BoundedFiniteProjective K := ⟨⟨0, k, hBound⟩, hProj⟩
  have hModel : HasPerfectModel p F K := ⟨k, U, hU, hAff, f, hf, ht, r, s, c, hc, hn⟩
  have hTensor {B : CommRingCat.{u}} {φ : A ⟶ B} (T : BaseExtension p φ) (q : ℕ) :
      Nonempty ((baseChange φ.hom K).homology (q : ℤ) ≅
        (baseCohomologyValue T.structureMap ⊤ q).obj (T.coefficient F)) :=
    ⟨cohomologyIsoOfTensor p F T (s T) (c T) (ht φ) q⟩
  refine ⟨K, hK, hModel, fun T q => hTensor T q, fun q => ?_⟩
  have he : (fun x : PrimeSpectrum A => Module.finrank x.asIdeal.ResidueField
      (fiberCohomology p F q x)) = fiberDimension K (q : ℤ) := by
    funext x
    obtain ⟨e⟩ := hTensor (residueExtension p x) q
    exact e.toLinearEquiv.finrank_eq.symm
  rw [he]
  exact fiberDimension_upperSemicontinuous K hK (q : ℤ)

open private affineHigherImageAndSectionClass from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FlatHigherImageBaseChange

open private comparison_of_flat from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.PerfectComplexFiberDimensions
open private isIsoOfOpenPullbacks comparisonPaste isIsoComparisonCongrBase
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FlatHigherImageBaseChange

private theorem comparison_comp_of_freeOpen [IsNoetherianRing A]
    (K : Cochain (↑A)) (hK : BoundedFiniteProjective K) (U : (Spec A).Opens)
    (hFree : ∀ i : ℤ, (U : Set (Spec A)) ⊆ Module.freeLocus A ((K).homology i))
    (φ : A ⟶ B) [IsOpenImmersion (Spec.map φ)]
    (hRange : Set.range (Spec.map φ) ⊆ (U : Set (Spec A)))
    (ψ : B ⟶ C) (i : ℤ) :
    IsIso (PerfectComplex.comparison (φ ≫ ψ).hom ((K).sc i)) := by
  have hflat : φ.hom.Flat := Flat.SpecMap_iff.mp inferInstance
  letI := comparison_of_flat φ.hom hflat ((K).sc i)
  letI := affineOpen_cohomology_baseChange K hK U hFree φ.hom
    (show IsOpenImmersion (Spec.map φ) from inferInstance) hRange ψ.hom i
  let e := ModuleCat.extendScalarsComp φ.hom ψ.hom
  let v := ((K).sc i).mapNatTrans e.hom
  haveI : IsIso v := by
    change IsIso (((K).sc i).mapNatIso e).hom
    infer_instance
  haveI : IsIso (ShortComplex.homologyMap v) :=
    (ShortComplex.homologyFunctor _).map_isIso v
  apply (isIso_comp_right_iff _ (ShortComplex.homologyMap v)).mp
  rw [show PerfectComplex.comparison (φ ≫ ψ).hom ((K).sc i) ≫ ShortComplex.homologyMap v =
      e.hom.app ((K).homology i) ≫
        (extend ψ.hom).map (PerfectComplex.comparison φ.hom ((K).sc i)) ≫
        PerfectComplex.comparison ψ.hom ((baseChange φ.hom K).sc i) from
    cohomology_baseChange_comp φ.hom ψ.hom K i]
  infer_instance

private theorem glueFreeOpen [IsNoetherianRing A] (p : X ⟶ Spec A)
    (F : X.Modules) (K : Cochain (↑A)) (hK : BoundedFiniteProjective K)
    (affineCase : ∀ {B : CommRingCat.{u}} {φ : A ⟶ B} (T : BaseExtension p φ) (q : ℕ),
      IsIso (PerfectComplex.comparison φ.hom ((K).sc (q : ℤ))) →
      IsIso (comparisonValueOnSquare T.cartesian q F)) :
    BaseChangeOnFreeOpen p F K := by
  intro U hFree Y T a b g h hg q
  apply isIsoOfOpenPullbacks
  intro x
  obtain ⟨B, j, hj, hxj, hU⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (hg ⟨x, rfl⟩)
  letI : IsOpenImmersion j := hj
  obtain ⟨C, i, hi, hxi, hji⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (show x ∈ g ⁻¹ᵁ j.opensRange from hxj)
  letI : IsOpenImmersion i := hi
  have hRange : Set.range (i ≫ g) ⊆ Set.range j := by
    rintro _ ⟨z, rfl⟩
    exact hji ⟨z, rfl⟩
  let k := IsOpenImmersion.lift j (i ≫ g) hRange
  have hk : k ≫ j = i ≫ g := IsOpenImmersion.lift_fac j (i ≫ g) hRange
  obtain ⟨φ, hφ⟩ := Spec.map_surjective j
  obtain ⟨ψ, hψ⟩ := Spec.map_surjective k
  letI : IsOpenImmersion (Spec.map φ) := hφ.symm ▸ hj
  have he : Spec.map (φ ≫ ψ) = i ≫ g := by rw [Spec.map_comp, hφ, hψ, hk]
  let a' := pullback.fst b i
  let b' := pullback.snd b i
  let h' : IsPullback a' b' b i := IsPullback.of_hasPullback b i
  let outer : BaseExtension p (φ ≫ ψ) :=
    ⟨_, a' ≫ a, b', he.symm ▸ h'.paste_horiz h⟩
  have h₀ := affineCase outer q
    (comparison_comp_of_freeOpen K hK U hFree φ (hφ.symm ▸ hU) ψ (q : ℤ))
  have h₁ := isIsoComparisonCongrBase he outer.cartesian (h'.paste_horiz h) q F h₀
  letI := SchemeFoundations.HigherImageBaseChangeMap.openRestriction h' q
    ((Scheme.Modules.pullback a).obj F)
  refine ⟨_, i, hi, hxi, ?_⟩
  rw [comparisonPaste SchemeFoundations.HigherImageBaseChangeMap.transitivity h h',
    isIso_comp_left_iff] at h₁
  letI := h₁
  exact IsIso.of_isIso_comp_right _
    (comparisonValueOnSquare h' q ((Scheme.Modules.pullback a).obj F) ≫
      (higherDirectImageValue b' q).map ((Scheme.Modules.pullbackComp a' a).hom.app F))

open private localizedAugmentation unit_on_sections_replacement target_on_sections_replacement
  exactUnitOnComplex from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperCechDerivedUnit

section CechNormalization

open CategoryTheory.Category
open Specs.AdvancedHomologicalAlgebra.RightDerivedComposition (comparisonValue)
open LinearAlgebraicGroups.Specs.OrderedCechComparison (pushforwardSectionsIso)
open SchemeFoundations.HigherImageBaseChangeMap (derivedModelIso)
open AdvancedHomologicalAlgebra.CechToCohomology (intUnit_isIso)

variable {Y : Scheme.{u}} (φ : A ⟶ B) (p : X ⟶ Spec A) (b : Y ⟶ Spec B)
    (a : Y ⟶ X) (w : a ≫ p = b ≫ Spec.map φ)
    {J : Type u} [LinearOrder J] (U : J → X.Opens) (F : X.Modules)

local notation "E" => sectionsFunctor (Over.mk p)
local notation "R" => restriction φ
local notation "Q" => DerivedCategory.Plus.Q
local notation "η" => Functor.rightDerivedFunctorPlusUnit
local notation "ℛ" => Functor.rightDerivedFunctorPlus

private abbrev cechSectionMap :=
  cechRestrictionPlus φ p b a w U (F := F) (G := (Scheme.Modules.pullback a).obj F)
    ((Scheme.Modules.pullbackPushforwardAdjunction a).unit.app F)

set_option maxHeartbeats 800000 in
/-- The geometric comparison is represented by the same resolution roof
in the Čech model and on injective resolutions. -/
private theorem cechRoof (T : BaseExtension p φ)
    (r : CechModelIso p U F)
    (s : CechModelIso T.structureMap (T.cover U) (T.coefficient F))
    (hc : CechModelsComputeUnit φ p U F T r s)
    (I : Model F) (J' : Model (T.coefficient F)) (L : UnitModel T.projection F I J') :
    let H := sectionsFunctor (Over.mk T.structureMap)
    let e := pushforwardSectionsIso (X := Over.mk p) (Y := Over.mk T.structureMap)
      φ.hom T.projection T.cartesian.w
    let source := r ≪≫ derivedModelIso E I
    let target := s ≪≫ derivedModelIso H J'
    letI := exactUnitOnComplex R ((H).mapCochainComplexPlus.obj J'.complex)
    (Q).map (cechSectionMap φ p T.structureMap T.projection T.cartesian.w U F) ≫
        (η R).app (groundCech T.structureMap (T.cover U) (T.coefficient F)) ≫
        (ℛ R).map target.hom ≫
        inv ((η R).app ((H).mapCochainComplexPlus.obj J'.complex)) ≫
        (Q).map (e.inv.mapCochainComplexPlus.app J'.complex) ≫
        (Q).map ((E).mapCochainComplexPlus.map (L).resolution) =
      source.hom ≫ (Q).map ((E).mapCochainComplexPlus.map (L).lift) := by
  dsimp only
  let H := sectionsFunctor (Over.mk T.structureMap)
  let P := Scheme.Modules.pushforward T.projection
  let e := pushforwardSectionsIso (X := Over.mk p) (Y := Over.mk T.structureMap)
    φ.hom T.projection T.cartesian.w
  let j := localizedAugmentation J'
  letI := intUnit_isIso P J'.complex J'.injective
  letI := intUnit_isIso E (L).replacement (L).injective
  letI := exactUnitOnComplex R ((H).mapCochainComplexPlus.obj J'.complex)
  obtain ⟨hcomp, h⟩ := hc
  let M := (DerivedCategory.Plus.singleFunctor T.scheme.Modules 0).obj (T.coefficient F)
  letI : IsIso ((comparisonValue H R).app M) := hcomp
  letI : (E).Additive := inferInstanceAs ((sectionsFunctor (Over.mk p)).Additive)
  letI : H.Additive := inferInstanceAs ((sectionsFunctor (Over.mk T.structureMap)).Additive)
  let after := (ℛ E).map ((ℛ P).map j.hom) ≫
    (ℛ E).map (inv ((η P).app J'.complex)) ≫
    (ℛ E).map ((Q).map (L).resolution) ≫ inv ((η E).app (L).replacement)
  have hsource := unit_on_sections_replacement p T.projection F L
  have htarget := target_on_sections_replacement φ p T.structureMap T.projection T.cartesian.w
    J'.complex j J'.injective (L).replacement (L).injective (L).resolution
  dsimp only at hsource htarget h
  have htarget' :
      (ℛ R).map (derivedModelIso H J').inv ≫
        inv ((comparisonValue H R).app M) ≫ e.inv.rightDerivedFunctorPlus.app M ≫
          (comparisonValue P E).app M ≫ after =
      inv ((η R).app (H.mapCochainComplexPlus.obj J'.complex)) ≫
        (Q).map (e.inv.mapCochainComplexPlus.app J'.complex) ≫
        (Q).map ((E).mapCochainComplexPlus.map L.resolution) := by
    apply (cancel_epi ((η R).app (H.mapCochainComplexPlus.obj J'.complex))).mp
    rw [IsIso.hom_inv_id_assoc]
    have hj : (derivedModelIso H J').inv =
        (η H).app J'.complex ≫ (ℛ H).map j.inv := rfl
    rw [hj]
    simpa only [after, assoc, Functor.map_comp] using htarget
  have h' := congrArg (fun m => m ≫ after) h
  simp only [assoc] at h'
  have hsource' : (derivedModelIso E I).inv ≫ (ℛ E).map (pullbackUnit T.projection F) ≫ after =
      (Q).map ((E).mapCochainComplexPlus.map L.lift) := by
    have hi : (derivedModelIso E I).inv =
        (η E).app I.complex ≫ (ℛ E).map (localizedAugmentation I).inv := rfl
    rw [hi]
    simpa only [after, assoc] using hsource
  simp only [Iso.trans_hom, assoc]
  rw [← htarget', ← Functor.map_comp_assoc]
  have hs : (s.hom ≫ (derivedModelIso H J').hom) ≫ (derivedModelIso H J').inv =
      s.hom := by simp
  erw [hs, h']
  rw [← hsource', Iso.hom_inv_id_assoc]

end CechNormalization

section ScalarComparison

open CategoryTheory.Category

variable (φ : A ⟶ B)

local notation "E" => extension φ
local notation "R" => restriction φ
local notation "adj" => ModuleCat.extendRestrictScalarsAdj φ.hom

private theorem scalarAdjointOnCycles (S : ShortComplex (ModuleCat.{u} A))
    (T : ShortComplex (ModuleCat.{u} B)) (v : (S).map E ⟶ T) :
    let u := (S).mapNatTrans (adj).unit ≫ (R).mapShortComplex.map v
    ((adj).homEquiv _ _) (cycleComparison φ.hom S ≫ ShortComplex.cyclesMap v) =
      ShortComplex.cyclesMap u ≫ compareCycles R T := by
  intro u
  apply (cancel_mono ((R).map T.iCycles)).mp
  rw [← (adj).homEquiv_naturality_right, assoc, ShortComplex.cyclesMap_i,
    cycleComparison_i_assoc, assoc, compareCycles_i]
  rw [(adj).homEquiv_naturality_left, (adj).homEquiv_unit]
  exact (ShortComplex.cyclesMap_i u).symm

private theorem scalarAdjointOnHomology (S : ShortComplex (ModuleCat.{u} A))
    (T : ShortComplex (ModuleCat.{u} B)) (v : (S).map E ⟶ T) :
    let u := (S).mapNatTrans (adj).unit ≫ (R).mapShortComplex.map v
    ((adj).homEquiv _ _) (PerfectComplex.comparison φ.hom S ≫ ShortComplex.homologyMap v) =
      ShortComplex.homologyMap u ≫ compareHomology R T := by
  intro u
  apply (cancel_epi (S).homologyπ).mp
  rw [← (adj).homEquiv_naturality_left, PerfectComplex.comparison_π_assoc,
    ShortComplex.homologyπ_naturality, ← assoc, (adj).homEquiv_naturality_right,
    scalarAdjointOnCycles, assoc, ← compareHomology_π,
    ShortComplex.homologyπ_naturality_assoc]
  rfl

private abbrev scalarUnadjoint {K : Cochain (↑A)} {L : Cochain (↑B)}
    (v : (extendComplex φ).obj K ⟶ L) : K ⟶ ((R).mapHomologicalComplex (.up ℤ)).obj L :=
  ((adj).unit.mapHomologicalComplex (.up ℤ)).app K ≫ ((R).mapHomologicalComplex (.up ℤ)).map v

private theorem scalarAdjointOfComplex (K : Cochain (↑A)) (L : Cochain (↑B))
    (v : (extendComplex φ).obj K ⟶ L) (n : ℤ) :
    ((adj).homEquiv _ _) (PerfectComplex.comparison φ.hom ((K).sc n) ≫ homologyMap v n) =
      homologyMap (scalarUnadjoint φ v) n ≫ compareHomology R ((L).sc n) :=
  scalarAdjointOnHomology φ ((K).sc n) ((L).sc n) ((shortComplexFunctor _ _ n).map v)

end ScalarComparison

section LocalizedHomology

open CategoryTheory.Category
open DerivedCategory.Plus (Q)
open SchemeFoundations.HigherImageBaseChangeMap (edge_on_model_homology)

private def localizedMap {D : Type*} [Category* D] [Abelian D] {V W : CochainComplex.Plus D}
    (n : ℤ) (f : (Q).obj V ⟶ (Q).obj W) : V.obj.homology n ⟶ W.obj.homology n :=
  (localizedHomology D n).inv.app V ≫
    (DerivedCategory.Plus.homologyFunctor D n).map f ≫ (localizedHomology D n).hom.app W

@[simp]
private theorem localizedMap_comp {D : Type*} [Category* D] [Abelian D]
    {V W Z : CochainComplex.Plus D} (n : ℤ) (f : (Q).obj V ⟶ (Q).obj W) (g : (Q).obj W ⟶ (Q).obj Z) :
    localizedMap n (f ≫ g) = localizedMap n f ≫ localizedMap n g := by
  simp [localizedMap, Functor.map_comp, assoc]

@[simp]
private theorem localizedMap_Q {D : Type*} [Category* D] [Abelian D]
    {V W : CochainComplex.Plus D} (n : ℤ) (f : V ⟶ W) :
    localizedMap n ((Q).map f) = homologyMap f.hom n := by
  unfold localizedMap
  erw [(localizedHomology D n).hom.naturality f, Iso.inv_hom_id_app_assoc]
  rfl

set_option maxHeartbeats 500000 in
private theorem localizedScalarNaturality (φ : A ⟶ B)
    {V W : CochainComplex.Plus (ModuleCat.{u} B)} (n : ℤ) (v : (Q).obj V ⟶ (Q).obj W) :
    let R := restriction φ
    letI := exactUnitOnComplex R W
    localizedMap n
        ((R).rightDerivedFunctorPlusUnit.app V ≫ (R).rightDerivedFunctorPlus.map v ≫
          inv ((R).rightDerivedFunctorPlusUnit.app W)) ≫
        compareHomology R (W.obj.sc n) =
      compareHomology R (V.obj.sc n) ≫ (R).map (localizedMap n v) := by
  dsimp only
  let R := restriction φ
  let RD := (R).rightDerivedFunctorPlus
  let H := DerivedCategory.Plus.homologyFunctor (ModuleCat.{u} A) n
  let HB := DerivedCategory.Plus.homologyFunctor (ModuleCat.{u} B) n
  let η := (R).rightDerivedFunctorPlusUnit
  letI := exactUnitOnComplex R W
  have hV := edge_on_model_homology R n V
  have hW := edge_on_model_homology R n W
  have hn := (edge R n).naturality v
  change (H).map (RD.map v) ≫ (edge R n).app ((Q).obj W) =
    (edge R n).app ((Q).obj V) ≫ (R).map (HB.map v) at hn
  change localizedMap n (η.app V ≫ RD.map v ≫ inv (η.app W)) ≫
      (termwiseHomology R n).app W.obj =
    (termwiseHomology R n).app V.obj ≫ R.map (localizedMap n v)
  rw [← hV, ← hW]
  simp only [localizedMap, Functor.map_comp, assoc, Iso.hom_inv_id_app_assoc]
  have hcancel : H.map (inv (η.app W)) ≫ H.map (η.app W) = 𝟙 _ := by
    rw [← H.map_comp, IsIso.inv_hom_id, H.map_id]
  erw [reassoc_of% hcancel, reassoc_of% hn]
  simp only [← Functor.map_comp_assoc, Iso.hom_inv_id_app_assoc]
  rfl

end LocalizedHomology

open private isIso_of_scalarMate scalarMate scalarMate_conjugate
  affineSections spectrumTopSections topRestriction spectrumPushforward
  classAt classAt_comp classAt_exact classAt_natTrans classAt_naturality
  pushforwardTop sectionLift_square
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FlatAffineComparisonNormalization

section AffineNormalization

open CategoryTheory.Category
open SchemeFoundations.DerivedSchemeSections (sections)

private abbrev homologyAfterExact {D E : Type*} [Category* D] [Category* E] [Abelian D] [Abelian E]
    (R : D ⥤ E) [(R).Additive] [PreservesFiniteLimits R] [PreservesFiniteColimits R]
    {V W : CochainComplex D ℤ} (n : ℤ) (v : V.homology n ⟶ W.homology n) :
    ((Ch R (.up ℤ)).obj V).homology n ⟶ ((Ch R (.up ℤ)).obj W).homology n :=
  ((V.sc n).mapHomologyIso R).hom ≫ (R).map v ≫ ((W.sc n).mapHomologyIso R).inv

@[simp]
private theorem homologyAfterExact_map
    {D E : Type*} [Category* D] [Category* E] [Abelian D] [Abelian E]
    (R : D ⥤ E) [(R).Additive] [PreservesFiniteLimits R] [PreservesFiniteColimits R]
    {V W : CochainComplex D ℤ} (n : ℤ) (v : V ⟶ W) :
    homologyAfterExact R n (homologyMap v n) = homologyMap ((Ch R (.up ℤ)).map v) n := by
  unfold homologyAfterExact
  erw [← ShortComplex.mapHomologyIso_hom_naturality_assoc, Iso.hom_inv_id, comp_id]
  rfl

@[simp]
private theorem homologyAfterExact_comp
    {D E : Type*} [Category* D] [Category* E] [Abelian D] [Abelian E]
    (R : D ⥤ E) [(R).Additive] [PreservesFiniteLimits R] [PreservesFiniteColimits R]
    {U V W : CochainComplex D ℤ} (n : ℤ)
    (v : U.homology n ⟶ V.homology n) (w : V.homology n ⟶ W.homology n) :
    homologyAfterExact R n (v ≫ w) = homologyAfterExact R n v ≫ homologyAfterExact R n w := by
  simp [homologyAfterExact, assoc, Functor.map_comp]

@[simp]
private theorem homologyAfterExact_inv
    {D E : Type*} [Category* D] [Category* E] [Abelian D] [Abelian E]
    (R : D ⥤ E) [(R).Additive] [PreservesFiniteLimits R] [PreservesFiniteColimits R]
    {V W : CochainComplex D ℤ} (n : ℤ) (v : V.homology n ⟶ W.homology n) [IsIso v] :
    inv (homologyAfterExact R n v) = homologyAfterExact R n (inv v) := by
  simp [homologyAfterExact, CategoryTheory.IsIso.inv_comp, Functor.map_inv, assoc]

variable (φ : A ⟶ B)

local notation "SA" => spectrumTopSections A
local notation "VA" => topRestriction A
local notation "GA" => affineSections A
local notation "GB" => affineSections B
local notation "G" => Scheme.Modules.pushforward (Spec.map φ)
local notation "R" => restriction φ
local notation "λΓ" => spectrumPushforward φ

set_option maxHeartbeats 750000 in
private theorem affineClassesOfRoof
    {K : CochainComplex (Spec A).Modules ℤ} {J : CochainComplex (Spec B).Modules ℤ}
    (n : ℤ) (r : ((Ch SA (.up ℤ)).obj K).homology n ⟶
      ((Ch SA (.up ℤ)).obj ((Ch G (.up ℤ)).obj J)).homology n)
    (d : (K).homology n ⟶ (G).obj (J.homology n))
    (hd : r ≫ classAt SA ((Ch G (.up ℤ)).obj J) n ≫ (SA).map (classAt G J n) =
        classAt SA K n ≫ (SA).map d) :
    homologyAfterExact VA n r ≫
        homologyMap (((λΓ).hom.mapHomologicalComplex (.up ℤ)).app J) n ≫
        classAt R ((Ch GB (.up ℤ)).obj J) n ≫ (R).map (classAt GB J n) =
      classAt GA K n ≫ (GA).map d ≫ (λΓ).hom.app (J.homology n) := by
  let JG := (Ch G (.up ℤ)).obj J
  let JB := (Ch GB (.up ℤ)).obj J
  let h := ((λΓ).hom.mapHomologicalComplex (.up ℤ)).app J
  let r' := homologyAfterExact VA n r
  have h₁ := classAt_comp GB R J n
  have h₂ := classAt_natTrans (λΓ).hom J n
  have h₃ := classAt_comp G GA J n
  have kI : classAt GA K n =
      ((((Ch SA (.up ℤ)).obj K).sc n).mapHomologyIso VA).hom ≫
        (VA).map (classAt SA K n) :=
    (classAt_comp SA VA K n).trans
      (congrArg (fun m => m ≫ (VA).map (classAt SA K n)) (classAt_exact VA _ n))
  have kJ : classAt GA JG n =
      ((((Ch SA (.up ℤ)).obj JG).sc n).mapHomologyIso VA).hom ≫
        (VA).map (classAt SA JG n) :=
    (classAt_comp SA VA JG n).trans
      (congrArg (fun m => m ≫ (VA).map (classAt SA JG n)) (classAt_exact VA _ n))
  have h₄ : r' ≫ classAt GA JG n ≫ (GA).map (classAt G J n) =
      classAt GA K n ≫ (GA).map d := by
    rw [kJ, kI]
    simp only [r', JG, homologyAfterExact, assoc, Iso.inv_hom_id_assoc]
    change _ ≫ (VA).map r ≫ (VA).map (classAt SA JG n) ≫ (VA).map ((SA).map (classAt G J n)) =
      _ ≫ (VA).map (classAt SA K n) ≫ (VA).map ((SA).map d)
    simpa only [Functor.map_comp, assoc] using congrArg
      (fun z => ((((Ch SA (.up ℤ)).obj K).sc n).mapHomologyIso VA).hom ≫ (VA).map z) hd
  calc
    _ = r' ≫ homologyMap h n ≫ classAt (GB ⋙ R) J n :=
      congrArg (fun m => r' ≫ homologyMap h n ≫ m) h₁.symm
    _ = r' ≫ classAt (G ⋙ GA) J n ≫ (λΓ).hom.app (J.homology n) :=
      congrArg (fun m => r' ≫ m) h₂
    _ = r' ≫ (classAt GA JG n ≫ (GA).map (classAt G J n)) ≫ (λΓ).hom.app (J.homology n) :=
      congrArg (fun m => r' ≫ m ≫ (λΓ).hom.app (J.homology n)) h₃
    _ = _ := by simpa only [assoc] using congrArg (· ≫ (λΓ).hom.app (J.homology n)) h₄

end AffineNormalization

section CechScalarComparison

open CategoryTheory.Category
open LinearAlgebraicGroups.Specs.OrderedCechComparison (intEmbedding)
open AdvancedHomologicalAlgebra.CechToCohomology (mapExtendIso)

open private mapExtendIso_inv_f from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperCechDerivedUnit

set_option maxHeartbeats 550000 in
private theorem cechScalarUnadjoint {Y : Scheme.{u}} (φ : A ⟶ B) (p : X ⟶ Spec A)
    (b : Y ⟶ Spec B) (a : Y ⟶ X) (w : a ≫ p = b ≫ Spec.map φ)
    {J : Type u} [LinearOrder J] (U : J → X.Opens) (F : X.Modules)
    (c : (extendComplex φ).obj (groundCech p U F).obj ⟶
      (groundCech b (pullCover a U) ((Scheme.Modules.pullback a).obj F)).obj)
    (hc : IsCechTensorComparison φ p b a w U
      ((Scheme.Modules.pullbackPushforwardAdjunction a).unit.app F) c) :
    scalarUnadjoint φ c = (cechSectionMap φ p b a w U F).hom := by
  let G := (Scheme.Modules.pullback a).obj F
  let K := cechNat p U F
  let L := cechNat b (pullCover a U) G
  let α := (Scheme.Modules.pullbackPushforwardAdjunction a).unit.app F
  let E := extension φ
  let R := restriction φ
  let adj := ModuleCat.extendRestrictScalarsAdj φ.hom
  apply HomologicalComplex.hom_ext
  intro i
  by_cases hi : i < 0
  · apply IsZero.eq_of_src
    exact (K).isZero_extend_X _ i ((ComplexShape.notMem_range_embeddingUpIntGE_iff 0 i).2 hi)
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (Int.le_of_not_gt hi)
    have hn : intEmbedding.f n = (n : ℤ) := by simp [intEmbedding]
    let eK := (K).extendXIso intEmbedding hn
    let eL := (L).extendXIso intEmbedding hn
    apply (cancel_epi eK.inv).mp
    apply (cancel_mono ((R).map eL.hom)).mp
    have heq := hc n
    change ((adj).homEquiv _ _) ((E).map eK.inv ≫ c.f (n : ℤ) ≫ eL.hom) =
      (cechRestriction φ p b a w U (F := F) (G := G) α).f n at heq
    have heq' : eK.inv ≫ (adj.unit.app _ ≫ R.map (c.f (n : ℤ))) ≫ R.map eL.hom =
        (cechRestriction φ p b a w U (F := F) (G := G) α).f n := by
      calc
        _ = (adj.homEquiv _ _) (E.map eK.inv ≫ c.f (n : ℤ) ≫ eL.hom) := by
          rw [adj.homEquiv_naturality_left eK.inv (c.f (n : ℤ) ≫ eL.hom),
            adj.homEquiv_naturality_right (c.f (n : ℤ)) eL.hom, adj.homEquiv_unit]
          simp only [assoc]
          rfl
        _ = _ := heq
    change (eK.inv ≫ ((adj).unit.app _ ≫ (R).map (c.f (n : ℤ)))) ≫ (R).map eL.hom =
      (eK.inv ≫ ((extendMap (cechRestriction φ p b a w U (F := F) (G := G) α)
        intEmbedding).f (n : ℤ) ≫ (mapExtendIso R L intEmbedding).inv.f (n : ℤ))) ≫ (R).map eL.hom
    rw [extendMap_f _ _ hn]
    let eRL := (((Ch R (.up ℕ)).obj L).extendXIso intEmbedding hn)
    change (eK.inv ≫ (adj.unit.app _ ≫ R.map (c.f (n : ℤ)))) ≫ R.map eL.hom =
      (eK.inv ≫ (eK.hom ≫ (cechRestriction φ p b a w U (F := F) (G := G) α).f n ≫
        eRL.inv) ≫ (mapExtendIso R L intEmbedding).inv.f (n : ℤ)) ≫ R.map eL.hom
    have hL : (mapExtendIso R L intEmbedding).inv.f (n : ℤ) ≫ R.map eL.hom = eRL.hom :=
      mapExtendIso_inv_f R L n
    simp only [assoc, Iso.inv_hom_id_assoc, hL, Iso.inv_hom_id, comp_id]
    simpa only [assoc] using heq'

private theorem comparison_naturality_short (φ : A ⟶ B)
    {S T : ShortComplex (ModuleCat.{u} A)} (t : S ⟶ T) :
    (extension φ).map (ShortComplex.homologyMap t) ≫ PerfectComplex.comparison φ.hom T =
      PerfectComplex.comparison φ.hom S ≫
        ShortComplex.homologyMap ((extension φ).mapShortComplex.map t) := by
  let E := PerfectComplex.extend φ.hom
  let v : S.map E ⟶ T.map E := E.mapShortComplex.map t
  haveI : Epi (E.map S.homologyπ) := Functor.map_epi _ _
  change E.map (ShortComplex.homologyMap t) ≫ PerfectComplex.comparison φ.hom T =
    PerfectComplex.comparison φ.hom S ≫ ShortComplex.homologyMap v
  apply (cancel_epi (E.map S.homologyπ)).mp
  rw [← Functor.map_comp_assoc, ShortComplex.homologyπ_naturality,
    Functor.map_comp, assoc, PerfectComplex.comparison_π, PerfectComplex.comparison_π_assoc]
  have hπ : (S.map E).homologyπ ≫ ShortComplex.homologyMap v =
      ShortComplex.cyclesMap v ≫ (T.map E).homologyπ :=
    ShortComplex.homologyπ_naturality v
  rw [hπ]
  suffices E.map (ShortComplex.cyclesMap t) ≫ cycleComparison φ.hom T =
      cycleComparison φ.hom S ≫ ShortComplex.cyclesMap v by
    simpa only [assoc] using congrArg (fun k => k ≫ (T.map E).homologyπ) this
  have hi : ShortComplex.cyclesMap v ≫ (T.map E).iCycles =
      (S.map E).iCycles ≫ E.map t.τ₂ := ShortComplex.cyclesMap_i v
  apply (cancel_mono (T.map E).iCycles).mp
  rw [assoc, cycleComparison_i, assoc, hi, cycleComparison_i_assoc]
  rw [← Functor.map_comp, ShortComplex.cyclesMap_i, Functor.map_comp]

private theorem comparison_naturality (φ : A ⟶ B)
    {K L : Cochain (↑A)} (v : K ⟶ L) (n : ℤ) :
    (extension φ).map (homologyMap v n) ≫ PerfectComplex.comparison φ.hom (L.sc n) =
      PerfectComplex.comparison φ.hom (K.sc n) ≫ homologyMap ((extendComplex φ).map v) n :=
  comparison_naturality_short φ ((shortComplexFunctor _ _ n).map v)

end CechScalarComparison

open CategoryTheory.Category in
private theorem homologyNaturality {D E F : Type*} [Category* D] [Category* E]
    [Category* F] [Abelian D] [Abelian E] [Abelian F]
    {P : D ⥤ E} {G : E ⥤ F} {H : D ⥤ F} [P.Additive] [G.Additive] [H.Additive]
    (e : P ⋙ G ≅ H) {K L : CochainComplex D ℤ} (v : K ⟶ L) (n : ℤ) :
    let E := Functor.mapHomologicalComplexCompIso e (.up ℤ)
    homologyMap ((Ch H (.up ℤ)).map v) n ≫ homologyMap (E.inv.app L) n =
      homologyMap (E.inv.app K) n ≫ homologyMap ((Ch G (.up ℤ)).map ((Ch P (.up ℤ)).map v)) n := by
  have h := (Functor.mapHomologicalComplexCompIso e (.up ℤ)).inv.naturality v
  simpa only [homologyMap_comp, Functor.comp_map] using congrArg (fun m => homologyMap m n) h

open CategoryTheory.Category in
private theorem localizedClassNaturality (φ : A ⟶ B)
    {V W : CochainComplex.Plus (ModuleCat.{u} B)} {Z : Cochain (↑B)}
    (n : ℤ) (v : DerivedCategory.Plus.Q.obj V ⟶ DerivedCategory.Plus.Q.obj W)
    (t : W.obj ⟶ Z) :
    let R := restriction φ
    letI := exactUnitOnComplex R W
    localizedMap n
        (R.rightDerivedFunctorPlusUnit.app V ≫ R.rightDerivedFunctorPlus.map v ≫
          inv (R.rightDerivedFunctorPlusUnit.app W)) ≫
        homologyMap ((Ch R (.up ℤ)).map t) n ≫ classAt R Z n =
      classAt R V.obj n ≫ R.map (localizedMap n v ≫ homologyMap t n) := by
  dsimp only
  rw [classAt_naturality, ← assoc, localizedScalarNaturality, assoc, ← CategoryTheory.Functor.map_comp]

open CategoryTheory.Category in
private theorem isIsoOfAdjointSquare {D E : Type*} [Category* D] [Category* E]
    {L : D ⥤ E} {R : E ⥤ D} (adj : L ⊣ R)
    {X X' : D} {Y Y' : E} {a : X ⟶ R.obj Y} {b : X' ⟶ R.obj Y'}
    (s : X ⟶ X') (t : Y ⟶ Y') [IsIso s] [IsIso t]
    (h : a ≫ R.map t = s ≫ b) (ha : IsIso ((adj.homEquiv _ _).symm a)) :
    IsIso ((adj.homEquiv _ _).symm b) := by
  have he : ((adj.homEquiv _ _).symm a) ≫ t = L.map s ≫ ((adj.homEquiv _ _).symm b) := by
    rw [← adj.homEquiv_naturality_right_symm, ← adj.homEquiv_naturality_left_symm, h]
  letI := ha
  rw [← isIso_comp_left_iff (L.map s), ← he]
  infer_instance

open CategoryTheory.Category in
private theorem isIsoLocalizedMap {D : Type*} [Category* D] [Abelian D]
    {V W : CochainComplex.Plus D} (n : ℤ)
    (e : DerivedCategory.Plus.Q.obj V ≅ DerivedCategory.Plus.Q.obj W) :
    IsIso (localizedMap n e.hom) := by
  unfold localizedMap
  infer_instance

section GeometricComparison

open CategoryTheory.Category
open SchemeFoundations.DerivedSchemeSections (sections)
open SchemeFoundations.HigherImageBaseChangeMap (derivedModelIso onCochainModels)
open LinearAlgebraicGroups.Specs.OrderedCechComparison
  (SchemeOverRing pushforwardSectionsIso)
open private sectionLiftThroughDirectImages sectionLiftOrdered
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FlatAffineComparisonNormalization

variable {φ : A ⟶ B} {p : X ⟶ Spec A} (T : BaseExtension p φ)
    (F : X.Modules) {J : Type u} [LinearOrder J] (U : J → X.Opens)

local notation "projection" => T.projection
local notation "b" => T.structureMap
local notation "G" => Scheme.Modules.pushforward (Spec.map φ)
local notation "N" => T.coefficient F
local notation "P" => Scheme.Modules.pushforward p
local notation "S" => Scheme.Modules.pushforward b
local notation "E" => sectionsFunctor (Over.mk p)
local notation "H" => sectionsFunctor (Over.mk b)
local notation "GA" => affineSections A
local notation "GB" => affineSections B
local notation "SA" => spectrumTopSections A
local notation "VA" => topRestriction A
local notation "R" => restriction φ
local notation "λΓ" => spectrumPushforward φ
local notation "χ" => pushforwardSectionsIso (X := Over.mk p) (Y := Over.mk b) φ.hom projection T.cartesian.w

set_option maxHeartbeats 350000 in
private theorem affineSectionsSquare (I' : CochainComplex.Plus T.scheme.Modules) :
    let K' := (Ch S (.up ℤ)).obj I'.obj
    let c := (Functor.mapHomologicalComplexCompIso (pushforwardSquare T.cartesian.w)
      (.up ℤ)).hom.app I'.obj
    let scalarIso := ((λΓ).hom.mapHomologicalComplex (.up ℤ)).app K'
    let topPush := (NatIso.mapHomologicalComplex (pushforwardTop (Over.mk p)) (.up ℤ)).app
      ((Scheme.Modules.pushforward projection).mapCochainComplexPlus.obj I').obj
    let topJ := (NatIso.mapHomologicalComplex (pushforwardTop (Over.mk b)) (.up ℤ)).app I'.obj
    (Ch GA (.up ℤ)).map c ≫ scalarIso ≫ (Ch R (.up ℤ)).map topJ.hom =
      topPush.hom ≫ ((χ).hom.mapCochainComplexPlus.app I').hom := by
  dsimp only
  have ht := sectionLift_square φ.hom (X := Over.mk p) (Y := Over.mk b)
    (a := projection) (J := I'.obj) T.cartesian.w (.up ℤ)
    (𝟙 ((Scheme.Modules.pushforward projection).mapCochainComplexPlus.obj I').obj)
  dsimp only [sectionLiftThroughDirectImages, sectionLiftOrdered] at ht
  rw [CategoryTheory.Functor.map_id, id_comp, CategoryTheory.Functor.map_id, id_comp] at ht
  apply HomologicalComplex.hom_ext
  intro n
  have he := congrArg (fun m => m.f n) ht
  simp only [HomologicalComplex.comp_f, Iso.app_hom, NatTrans.mapHomologicalComplex_app_f,
    NatIso.mapHomologicalComplex_hom_app_f, Functor.mapHomologicalComplexCompIso_hom_app_f,
    Functor.mapHomologicalComplex_map_f, Functor.mapHomologicalComplex_obj_X,
    NatTrans.mapCochainComplexPlus_app_hom, Functor.isoWhiskerRight_hom,
    Functor.whiskerRight_app, Functor.whiskerLeft_app, NatTrans.comp_app, CommRingCat.of_carrier, CommRingCat.ofHom_hom,
    assoc] at he ⊢
  exact he

set_option maxHeartbeats 400000 in
private theorem cechAffineComparison (r : CechModelIso p U F)
    (s : CechModelIso b (T.cover U) N) (hc : CechModelsComputeUnit φ p U F T r s)
    (q : ℕ) (hF : F.IsQuasicoherent) (hN : (N).IsQuasicoherent)
    [QuasiCompact p] [QuasiSeparated p] [QuasiCompact b] [QuasiSeparated b]
    (hd : IsIso (((ModuleCat.extendRestrictScalarsAdj φ.hom).homEquiv _ _).symm
      (homologyMap (cechSectionMap φ p b projection T.cartesian.w U F).hom (q : ℤ) ≫
        compareHomology R ((groundCech b (T.cover U) N).obj.sc (q : ℤ))))) :
    IsIso (comparisonValueOnSquare T.cartesian q F) := by
  obtain ⟨I⟩ := SchemeFoundations.HigherImageBaseChangeMap.modelExists F
  obtain ⟨I'⟩ := SchemeFoundations.HigherImageBaseChangeMap.modelExists N
  obtain ⟨L⟩ := SchemeFoundations.HigherImageBaseChangeMap.unitModelExists projection F I I'
  let n : ℤ := q
  let K := (Ch P (.up ℤ)).obj I.complex.obj
  let K' := (Ch S (.up ℤ)).obj I'.complex.obj
  let v := (Ch P (.up ℤ)).map (L).lift.hom
  let ρ := (Ch P (.up ℤ)).map (L).resolution.hom
  let c := (Functor.mapHomologicalComplexCompIso (pushforwardSquare T.cartesian.w) (.up ℤ)).hom.app
    I'.complex.obj
  let scalarIso := ((λΓ).hom.mapHomologicalComplex (.up ℤ)).app K'
  let topI := (NatIso.mapHomologicalComplex (pushforwardTop (Over.mk p)) (.up ℤ)).app I.complex.obj
  let topL := (NatIso.mapHomologicalComplex (pushforwardTop (Over.mk p)) (.up ℤ)).app
    (L).replacement.obj
  let topPush := (NatIso.mapHomologicalComplex
    (pushforwardTop (Over.mk p)) (.up ℤ)).app ((Scheme.Modules.pushforward projection).mapCochainComplexPlus.obj I'.complex).obj
  let topJ := (NatIso.mapHomologicalComplex (pushforwardTop (Over.mk b)) (.up ℤ)).app I'.complex.obj
  let t := (χ).inv.mapCochainComplexPlus.app I'.complex
  let d := (modelIso P I q).inv ≫ unadjointed T.cartesian.w q F ≫
    (G).map (modelIso S I' q).hom
  obtain ⟨hr, r₀, hr₀, hClasses⟩ := onCochainModels T.cartesian q F I I' L ⊤
  letI : IsIso (homologyMap ((Ch SA (.up ℤ)).map ρ) n) := hr
  have hr₀' : r₀ =
      homologyMap ((Ch SA (.up ℤ)).map v) n ≫ inv (homologyMap ((Ch SA (.up ℤ)).map ρ) n) ≫
        homologyMap ((Ch SA (.up ℤ)).map c) n := hr₀
  let rΓ := homologyAfterExact VA n r₀ ≫ homologyMap scalarIso n
  have hΓ := affineClassesOfRoof φ (K := K) (J := K') n r₀ d hClasses
  change rΓ ≫ classAt R ((Ch GB (.up ℤ)).obj K') n ≫ (R).map (classAt GB K' n) =
      classAt GA K n ≫ (GA).map d ≫ (λΓ).hom.app (K'.homology n) at hΓ
  haveI : IsIso (homologyMap ((Ch GA (.up ℤ)).map ρ) n) := by
    rw [show homologyMap ((Ch GA (.up ℤ)).map ρ) n =
      homologyAfterExact VA n (homologyMap ((Ch SA (.up ℤ)).map ρ) n) from
        (homologyAfterExact_map VA n ((Ch SA (.up ℤ)).map ρ)).symm]
    dsimp [homologyAfterExact]
    infer_instance
  have hΓ' : rΓ = homologyMap ((Ch GA (.up ℤ)).map v) n ≫
      inv (homologyMap ((Ch GA (.up ℤ)).map ρ) n) ≫
      homologyMap ((Ch GA (.up ℤ)).map c) n ≫ homologyMap scalarIso n := by
    dsimp only [rΓ]
    rw [hr₀']
    simp only [homologyAfterExact_comp, ← homologyAfterExact_inv, homologyAfterExact_map, assoc]
    rfl
  have hTop : ((Ch GA (.up ℤ)).map c) ≫ scalarIso ≫ (Ch R (.up ℤ)).map topJ.hom =
      topPush.hom ≫ ((χ).hom.mapCochainComplexPlus.app I'.complex).hom :=
    affineSectionsSquare T I'.complex
  let δ := homologyMap (cechSectionMap φ p b projection T.cartesian.w U F).hom n ≫
    classAt R (groundCech b (T.cover U) N).obj n
  let iΓ := localizedMap n (r ≪≫ derivedModelIso E I).hom ≫ homologyMap topI.inv n
  let jΓ := localizedMap n (s ≪≫ derivedModelIso H I').hom ≫ homologyMap topJ.inv n
  let ρΓ := homologyMap ((Ch GA (.up ℤ)).map ρ) n
  let tail := homologyMap topL.inv n ≫ inv ρΓ ≫
    homologyMap ((Ch GA (.up ℤ)).map c) n ≫ homologyMap scalarIso n
  have hℓ : homologyMap ((E).mapCochainComplexPlus.map (L).lift).hom n ≫ tail =
      homologyMap topI.inv n ≫ rΓ := by
    change homologyMap ((Ch E (.up ℤ)).map L.lift.hom) n ≫ tail =
      homologyMap topI.inv n ≫ rΓ
    have hvH : homologyMap ((Ch E (.up ℤ)).map L.lift.hom) n ≫ homologyMap topL.inv n =
      homologyMap topI.inv n ≫ homologyMap ((Ch GA (.up ℤ)).map v) n :=
      homologyNaturality (pushforwardTop (Over.mk p)) L.lift.hom n
    simp only [tail, hΓ']
    rw [reassoc_of% hvH]
  have hρ : homologyMap t.hom n ≫ homologyMap ((E).mapCochainComplexPlus.map (L).resolution).hom n ≫ tail =
      homologyMap ((Ch R (.up ℤ)).map topJ.inv) n := by
    change homologyMap t.hom n ≫ homologyMap ((Ch E (.up ℤ)).map L.resolution.hom) n ≫ tail =
      homologyMap ((Ch R (.up ℤ)).map topJ.inv) n
    have hvH : homologyMap ((Ch E (.up ℤ)).map L.resolution.hom) n ≫ homologyMap topL.inv n =
      homologyMap topPush.inv n ≫ homologyMap ((Ch GA (.up ℤ)).map ρ) n :=
      homologyNaturality (pushforwardTop (Over.mk p)) L.resolution.hom n
    have htop' : t.hom ≫ topPush.inv ≫ ((Ch GA (.up ℤ)).map c) ≫ scalarIso =
        (Ch R (.up ℤ)).map topJ.inv := by
      apply (cancel_mono ((Ch R (.up ℤ)).map topJ.hom)).mp
      simp only [assoc]
      rw [hTop]
      simp only [Iso.inv_hom_id_assoc, ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]
      exact ((NatIso.mapHomologicalComplex χ (.up ℤ)).app I'.complex.obj).inv_hom_id
    dsimp only [tail, ρΓ]
    rw [reassoc_of% hvH, IsIso.hom_inv_id_assoc]
    rw [← homologyMap_comp, ← homologyMap_comp, ← homologyMap_comp, htop']
  let u := (restriction φ).rightDerivedFunctorPlusUnit
  let DR := (restriction φ).rightDerivedFunctorPlus
  let rightC := groundCech b (T.cover U) N
  letI := exactUnitOnComplex R ((H).mapCochainComplexPlus.obj I'.complex)
  let zmap := u.app rightC ≫ DR.map (s ≪≫ derivedModelIso H I').hom ≫
    inv (u.app ((H).mapCochainComplexPlus.obj I'.complex))
  have hRoof :
      DerivedCategory.Plus.Q.map (cechSectionMap φ p b projection T.cartesian.w U F) ≫ zmap ≫
        DerivedCategory.Plus.Q.map t ≫
        DerivedCategory.Plus.Q.map ((E).mapCochainComplexPlus.map L.resolution) =
      (r ≪≫ derivedModelIso E I).hom ≫
        DerivedCategory.Plus.Q.map ((E).mapCochainComplexPlus.map L.lift) := by
    simpa only [zmap, assoc] using cechRoof φ p U F T r s hc I I' L
  have hCech := congrArg (fun z => localizedMap n z) hRoof
  simp only [localizedMap_comp, localizedMap_Q] at hCech
  have h := congrArg (fun m => m ≫ tail) hCech
  simp only [assoc, hℓ, hρ] at h
  have hT := localizedClassNaturality φ (Z := (Ch GB (.up ℤ)).obj K') n
    (s ≪≫ derivedModelIso H I').hom topJ.inv
  have hδ : δ ≫ (R).map jΓ = iΓ ≫ rΓ ≫ classAt R ((Ch GB (.up ℤ)).obj K') n := by
    calc
      _ = homologyMap (cechSectionMap φ p b projection T.cartesian.w U F).hom n ≫
          localizedMap n zmap ≫ homologyMap ((Ch R (.up ℤ)).map topJ.inv) n ≫
          classAt R ((Ch GB (.up ℤ)).obj K') n := by
        dsimp only [δ, jΓ]
        simpa only [assoc, zmap, rightC, u, DR] using congrArg
          (fun m => homologyMap (cechSectionMap φ p b projection T.cartesian.w U F).hom n ≫ m)
          hT.symm
      _ = _ := by
        rw [reassoc_of% h]
        simp only [iΓ, assoc]
  letI : IsIso (classAt SA K n) := (affineHigherImageAndSectionClass p F hF q).2 I
  letI : IsIso (classAt (spectrumTopSections B) K' n) :=
    (affineHigherImageAndSectionClass b N hN q).2 I'
  letI : IsIso (classAt GA K n) := by
    rw [classAt_comp SA VA, classAt_exact]
    exact IsIso.comp_isIso' inferInstance ((VA).map_isIso _)
  letI : IsIso (classAt GB K' n) := by
    rw [classAt_comp (spectrumTopSections B) (topRestriction B), classAt_exact]
    exact IsIso.comp_isIso' inferInstance ((topRestriction B).map_isIso _)
  haveI : IsIso iΓ := by
    letI := isIsoLocalizedMap n (r ≪≫ derivedModelIso E I)
    dsimp only [iΓ]
    infer_instance
  haveI : IsIso jΓ := by
    letI := isIsoLocalizedMap n (s ≪≫ derivedModelIso H I')
    dsimp only [jΓ]
    infer_instance
  let adj := ModuleCat.extendRestrictScalarsAdj φ.hom
  let dΓ := (GA).map d ≫ (λΓ).hom.app (K'.homology n)
  have hs : δ ≫ (R).map (jΓ ≫ classAt GB K' n) =
      (iΓ ≫ classAt GA K n) ≫ dΓ := by
    rw [(R).map_comp, ← assoc, hδ]
    simpa only [dΓ, assoc] using congrArg (fun m => iΓ ≫ m) hΓ
  have hD : IsIso (((adj).homEquiv _ _).symm dΓ) :=
    isIsoOfAdjointSquare adj (iΓ ≫ classAt GA K n) (jΓ ≫ classAt GB K' n) hs hd
  have hm := scalarMate_conjugate φ (modelIso P I q) (modelIso S I' q) d hD
  have hm' : IsIso (scalarMate φ (unadjointed T.cartesian.w q F)) := by
    dsimp only [higherDirectImageValue]
    simpa only [d, assoc, Iso.hom_inv_id_assoc, ← (G).map_comp, Iso.hom_inv_id, (G).map_id,
      comp_id] using hm
  apply isIso_of_scalarMate φ (FlatHigherImageBaseChange.quasiCoherent p F hF q)
    (FlatHigherImageBaseChange.quasiCoherent b N hN q)
  simpa only [comparisonValueOnSquare, Equiv.apply_symm_apply] using hm'

end GeometricComparison

set_option maxHeartbeats 900000 in
private theorem affineComparisonOfPerfectModel
    {J : Type u} [LinearOrder J] [Fintype J] (U : J → X.Opens) (p : X ⟶ Spec A)
    [IsProper p] (F : X.Modules) (hF : F.IsQuasicoherent)
    (hU : (⨆ j, U j) = ⊤) (hAff : ∀ j, IsAffineOpen (U j))
    {K : Cochain (↑A)} (f : K ⟶ (groundCech p U F).obj) (hf : QuasiIso f)
    {φ : A ⟶ B} (T : BaseExtension p φ) (ht : QuasiIso ((extendComplex φ).map f))
    (r : CechModelIso p U F)
    (s : CechModelIso T.structureMap (T.cover U) (T.coefficient F))
    (c : (extendComplex φ).obj (groundCech p U F).obj ≅
       (groundCech T.structureMap (T.cover U) (T.coefficient F)).obj)
    (hc : HasBaseComparison p F U φ T r s c) (q : ℕ)
    (hQ : IsIso (PerfectComplex.comparison φ.hom ((K).sc (q : ℤ)))) :
    IsIso (comparisonValueOnSquare T.cartesian q F) := by
  let n : ℤ := q
  letI : IsProper T.structureMap := MorphismProperty.of_isPullback T.cartesian inferInstance
  letI := hf
  letI := ht
  letI := hQ
  let g := PerfectComplex.comparison φ.hom ((groundCech p U F).obj.sc n)
  haveI : IsIso g := by
    rw [← isIso_comp_left_iff ((extension φ).map (homologyMap f n)),
      comparison_naturality]
    infer_instance
  let adj := ModuleCat.extendRestrictScalarsAdj φ.hom
  have h := scalarAdjointOfComplex φ (groundCech p U F).obj
    (groundCech T.structureMap (T.cover U) (T.coefficient F)).obj c.hom n
  rw [cechScalarUnadjoint φ p T.structureMap T.projection T.cartesian.w U F c.hom hc.1] at h
  have hm := congrArg ((adj).homEquiv _ _).symm h
  rw [Equiv.symm_apply_apply] at hm
  apply cechAffineComparison T F U r s hc.2 q hF
    (ProperPerfectCohomologyModel.base_coefficient_quasicoherent T F hF U hU hAff)
  have hIso : IsIso (g ≫ homologyMap c.hom n) := inferInstance
  exact hm ▸ hIso

open private coherent_isQuasicoherent from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CoherentModules

/-- The proper case uses the same finite projective model for semicontinuity
and for the ordinary comparison on the locally free locus. -/
theorem properBaseChange : properBaseChangeType.{u} := by
  intro A _ X p _ F hF hFlat
  obtain ⟨K, hK, hModel, hTensor, hUpper⟩ := properModelAndSemicontinuity p F hF hFlat
  refine ⟨K, hK, hModel, hTensor, hUpper, glueFreeOpen p F K hK ?_⟩
  obtain ⟨k, U, hU, hAff, f, hf, ht, r, s, c, hc, _⟩ := hModel
  intro B φ T q hQ
  exact affineComparisonOfPerfectModel U p F (coherent_isQuasicoherent hF)
    hU hAff f hf T (ht φ) r (s T) (c T) (hc T) q hQ
end SchemeFoundations.CoherentBaseChange
