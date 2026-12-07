import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.AcyclicPushforwardCohomology
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DerivedSchemeSections
import MathGenome.Internal.AdvancedHomologicalAlgebra.AdvancedHomologicalAlgebra.LerayAndDegenerations
import MathGenome.Internal.AdvancedHomologicalAlgebra.AdvancedHomologicalAlgebra.GroupHochschildSerre
import MathGenome.Internal.AdvancedHomologicalAlgebra.AdvancedHomologicalAlgebra.LieHochschildSerre
import Batteries.Tactic.OpenPrivate

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Functor CategoryTheory.Limits
open AdvancedHomologicalAlgebra
open AdvancedHomologicalAlgebra.GrothendieckSpectralSequence
open AdvancedHomologicalAlgebra.GrothendieckEdges
open AdvancedHomologicalAlgebra.G05FilteredEdges
open AdvancedHomologicalAlgebra.FiniteFiltrationConvergence
open Specs.AdvancedHomologicalAlgebra.ClassicalDerivedValues
open SchemeFoundations.DerivedSchemeSections
open Specs.SchemeFoundations.AcyclicPushforwardCohomology

universe u

namespace SchemeFoundations.AcyclicPushforwardCohomology

attribute [local instance] HasDerivedCategory.standard

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
set_option quotPrecheck false
set_option maxHeartbeats 600000
set_option linter.unusedSectionVars false

theorem derivedComposition : derivedCompositionType.{u} :=
  ⟨composition, compositionOnOpen⟩

open private columnEdge_isIso from
  MathGenome.Internal.AdvancedHomologicalAlgebra.AdvancedHomologicalAlgebra.LerayAndDegenerations

section AtOpen

variable {X Y : Scheme.{u}} {f : X ⟶ Y} {U : Y.Opens}

local notation "P" => Scheme.Modules.pushforward f
local notation "G" => sections U

/-- Transfer a support condition from nonnegative bidegrees to the indexed
second page, also using its first-quadrant support. -/
private theorem pageZeroOfSupport {L : Package P G} (E : ObjectEdges P G L) (M : X.Modules) (S : ℤ → ℤ → Prop)
    (h : ∀ p q : ℕ, S p ((p : ℤ) + q) →
      IsZero (((rightValue P q ⋙ rightValue G p).obj M))) :
    ∀ p t : ℤ, S p t → IsZero (((objectSequence P G L).obj M).page 0 p t) := by
  intro p t hpt
  by_cases hQ : p < 0 ∨ t < p
  · exact E.objectCase.quadrant M p t hQ
  · let i := p.toNat
    let j := (t - p).toNat
    have hi : (i : ℤ) = p := Int.toNat_of_nonneg (by omega)
    have hij : (i : ℤ) + j = t := by dsimp [i, j]; omega
    rw [← hi, ← hij] at hpt ⊢
    exact (h i j hpt).of_iso ((E.objectCase.secondIso i j).app M)

private theorem filteredEqualsRealized {L : Package P G} (E : ObjectEdges P G L) (M : X.Modules) :
    E.filtered M = realizedEdges G
      (modelData G L.row ((Functor.rightDerivedFunctorPlus P).obj
        ((DerivedCategory.Plus.singleFunctor X.Modules 0).obj M)))
      (modelIso G L.row ((Functor.rightDerivedFunctorPlus P).obj
        ((DerivedCategory.Plus.singleFunctor X.Modules 0).obj M)))
      (E.objectCase.quadrant M) := by
  let K := (Functor.rightDerivedFunctorPlus P).obj ((DerivedCategory.Plus.singleFunctor X.Modules 0).obj M)
  let A := modelData G L.row K
  let e := modelIso G L.row K
  let Q := E.objectCase.quadrant M
  let Q' := realizedQuadrant G A e Q
  have hE := E.filtered_formulas M
  apply EdgeData.ext
  · funext n
    haveI := EdgesAndFiveTerms.row_closedToPage_epi A.filtration A.pages
      A.convergence.finite Q' (n : ℤ)
    haveI : IsIso (e.inv.page 0 n n) := ((pageEval 0 n n).mapIso e).isIso_inv
    apply (cancel_epi (closedToPage A.filtration A.pages 2 (n : ℤ) (n : ℤ) ≫
      e.inv.page 0 n n)).1
    exact (hE.row n).trans (realized_row_formula G A e Q n).symm
  · funext n
    haveI : IsIso (cohomologyPiece A.filtration 0 n).arrow :=
      (Subobject.isIso_arrow_iff_eq_top _).2
        (EdgesAndFiveTerms.cohomologyPiece_zero_eq_top A.filtration A.pages
          A.convergence.finite Q' n)
    haveI : Epi (EdgesAndFiveTerms.ambientClass A.filtration 0 n) := by
      dsimp only [EdgesAndFiveTerms.ambientClass]
      infer_instance
    haveI : IsIso (e.inv.target n) := ((targetEval n).mapIso e).isIso_inv
    apply (cancel_epi ((EdgesAndFiveTerms.ambientClass A.filtration 0 n ≫
      (A.targetIso n).hom) ≫ e.inv.target n)).1
    exact (hE.column n).trans (realized_column_formula G A e Q n).symm

private theorem rowDegeneration {L : Package P G} (E : ObjectEdges P G L) (M : X.Modules)
    (h : ∀ q : ℕ, 0 < q → IsZero ((higherDirectImage f q).obj M))
    (n : ℕ) : IsIso ((rowEdgeValue f U L n).app M) := by
  have hZ : ∀ p t : ℤ, t ≠ p → IsZero (((objectSequence P G L).obj M).page 0 p t) :=
    pageZeroOfSupport E M (fun p t => t ≠ p) fun p q hq => by
      haveI : (rightValue G p).Additive := by
        dsimp [rightValue]
        infer_instance
      exact (rightValue G p).map_isZero
        ((h q (by omega)).of_iso ((higherDirectImageModelIso f q).app M))
  haveI : IsIso ((E.filtered M).row n) := by
    rw [filteredEqualsRealized E M]
    exact realized_row_isIso_of_support G _ _ (E.objectCase.quadrant M) hZ n
  haveI : IsIso ((derivedFirstEdge P G L n).app M) :=
    IsIso.of_isIso_fac_left (E.first_comparison n M)
  change IsIso ((isoWhiskerLeft P (cohomologyModelIso U n)).inv.app M ≫
    (derivedFirstEdge P G L n).app M ≫ (targetCohomologyIso f U n).hom.app M)
  infer_instance

private theorem columnDegeneration {L : Package P G} (E : ObjectEdges P G L) (M : X.Modules)
    (h : ∀ p q : ℕ, 0 < p →
      IsZero ((cohomology U p).obj ((higherDirectImage f q).obj M)))
    (n : ℕ) : IsIso ((columnEdgeValue f U L E n).app M) := by
  let K := (Functor.rightDerivedFunctorPlus P).obj ((DerivedCategory.Plus.singleFunctor X.Modules 0).obj M)
  let A := modelData G L.row K
  let e := modelIso G L.row K
  let Q' := realizedQuadrant G A e (E.objectCase.quadrant M)
  have hZ : ∀ p t : ℤ, p ≠ 0 → IsZero (PageCohomology.object A.filtration A.pages 2 p t) := by
    intro p t hp
    have hz := pageZeroOfSupport E M (fun p _ => p ≠ 0) (fun i j hi => by
      let hModel := (isoWhiskerRight (higherDirectImageModelIso f j) (rightValue G i)) ≪≫
        isoWhiskerLeft (higherDirectImage f j) (cohomologyModelIso U i)
      exact (h i j (by omega)).of_iso (hModel.app M)) p t hp
    exact hz.of_iso ((pageEval 0 p t).mapIso e).symm
  haveI : IsIso ((modelEdges G A Q').column (n : ℤ) (by omega)) :=
    columnEdge_isIso A.filtration A.pages A.convergence.finite (modelEdges G A Q') hZ n (by omega)
  haveI : IsIso ((modelDiagramEdges G A Q').column n) := by
    change IsIso ((A.targetIso n).inv ≫ (modelEdges G A Q').column n (by omega))
    infer_instance
  haveI : IsIso ((E.filtered M).column n) := by
    rw [filteredEqualsRealized E M]
    exact transport_column_isIso e _ n
  haveI : IsIso ((classicalColumn P G (E.truncation n) E.degreeZero).app M) :=
    IsIso.of_isIso_fac_left (E.second_comparison n M)
  change IsIso ((targetCohomologyIso f U n).inv.app M ≫
    (classicalColumn P G (E.truncation n) E.degreeZero).app M ≫
    (isoWhiskerRight (higherDirectImageModelIso f n) G).hom.app M)
  infer_instance

end AtOpen

theorem leray : lerayType.{u} := by
  intro X Y f U
  let P := Scheme.Modules.pushforward f
  let G := sections U
  have hP (I : X.Modules) (hI : Injective I) :
      Specs.AdvancedHomologicalAlgebra.AcyclicTermComparison.rightAcyclicValue G (P.obj I) :=
    (AcyclicTermComparison.rightVanishing _ _ G _).mpr fun n =>
      (pushforwardAcyclic f I hI U n).of_iso ((cohomologyModelIso U (n + 1)).app _)
  obtain ⟨L, ⟨E⟩⟩ := grothendieck_edges X.Modules Y.Modules (ModuleCat.{u} Γ(Y, U)) P G hP
  exact ⟨L, E, rowDegeneration E, columnDegeneration E⟩

section EdgeNaturality

open AdvancedHomologicalAlgebra.GroupHochschildSerre
open Specs.AdvancedHomologicalAlgebra.RightDerivedComposition
open AdvancedHomologicalAlgebra.CechToCohomology (natRightDerivedIso)

set_option backward.isDefEq.respectTransparency.types false

open private compositionUnit_app exactHomologyIso exactHomologyIso_stalk from
  MathGenome.Internal.AdvancedHomologicalAlgebra.AdvancedHomologicalAlgebra.GroupHochschildSerre

section ExactPostcomposition
variable {B C D : Type*} [Category* B] [Category* C] [Category* D]
  [Abelian B] [Abelian C] [Abelian D]
  [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory D]
  [EnoughInjectives B] [EnoughInjectives C]
  (F : B ⥤ C) (T : C ⥤ D) [F.Additive] [T.Additive]

private theorem mapPlusStalkIso_comp (n : ℤ) (X : B) :
    (mapPlusStalkIso (F ⋙ T) n X).inv =
      (mapPlusStalkIso T n (F.obj X)).inv ≫
        T.mapCochainComplexPlus.map (mapPlusStalkIso F n X).inv := by
  apply (CochainComplex.Plus.ι D).map_injective
  exact HomologicalComplex.singleMapHomologicalComplex_comp_inv_app F T (.up ℤ) n X

private theorem stalkDerivedApp_comp (n : ℤ) (X : B) :
    stalkDerivedApp (F ⋙ T) n X ≫
      (comparisonValue F T).app ((DerivedCategory.Plus.singleFunctor B n).obj X) =
    stalkDerivedApp T n (F.obj X) ≫ T.rightDerivedFunctorPlus.map (stalkDerivedApp F n X) := by
  let K := plusStalkObj B n X
  let Q := DerivedCategory.Plus.Q (C := D)
  change (Q.map (mapPlusStalkIso (F ⋙ T) n X).inv ≫ (F ⋙ T).rightDerivedFunctorPlusUnit.app K) ≫
    (comparisonValue F T).app (DerivedCategory.Plus.Q.obj K) = _
  simp only [stalkDerivedApp, Category.assoc, compositionUnit_app, mapPlusStalkIso_comp, Functor.map_comp]
  have h := T.rightDerivedFunctorPlusUnit.naturality (mapPlusStalkIso F n X).inv
  simp only [Functor.comp_map] at h
  rw [reassoc_of% h]

variable [PreservesFiniteLimits F] [PreservesFiniteLimits T] [PreservesFiniteColimits T]

private theorem hyperPostcompose_stalk (n : ℤ) (X : B) :
    (rightDerivedStalkHomologyIso (F ⋙ T) n).inv.app X ≫
      (hyperPostcomposeValue F T n).app ((DerivedCategory.Plus.singleFunctor B n).obj X) =
    T.map ((rightDerivedStalkHomologyIso F n).inv.app X) := by
  let HD := DerivedCategory.Plus.homologyFunctor D n
  let S := DerivedCategory.Plus.singleFunctor C n
  let s := (singlePlusHomologyIso (B := C) n).app (F.obj X)
  have hnorm₁ :
      (rightDerivedStalkHomologyIso (F ⋙ T) n).inv.app X =
        (singlePlusHomologyIso (B := D) n).inv.app (T.obj (F.obj X)) ≫
          HD.map (stalkDerivedApp (F ⋙ T) n X) :=
    stalkDerivedApp_homology_normalization (F ⋙ T) n X
  have hnorm₂ :
      (rightDerivedStalkHomologyIso F n).inv.app X =
        s.inv ≫ (DerivedCategory.Plus.homologyFunctor C n).map (stalkDerivedApp F n X) :=
    stalkDerivedApp_homology_normalization F n X
  rw [hnorm₁, hnorm₂]
  simp only [hyperPostcomposeValue, derivedColumn_exact T n, NatTrans.comp_app,
    whiskerRight_app, whiskerLeft_app, associator_inv_app, Category.comp_id, Category.assoc]
  let K := (DerivedCategory.Plus.singleFunctor B n).obj X
  let hd := (singlePlusHomologyIso (B := D) n).inv.app (T.obj (F.obj X))
  let b := (exactHomologyIso T n).hom.app (F.rightDerivedFunctorPlus.obj K)
  change hd ≫ HD.map (stalkDerivedApp (F ⋙ T) n X) ≫
    HD.map ((comparisonValue F T).app K) ≫ b = _
  rw [← HD.map_comp_assoc, stalkDerivedApp_comp, HD.map_comp, Category.assoc]
  have h := (exactHomologyIso T n).hom.naturality (stalkDerivedApp F n X)
  simp only [Functor.comp_map] at h
  rw [h]
  have hs := exactHomologyIso_stalk T n (F.obj X)
  change (exactHomologyIso T n).hom.app (S.obj (F.obj X)) ≫ T.map s.hom =
    (rightDerivedStalkHomologyIso T n).hom.app (F.obj X) at hs
  have hstalk :
      (singlePlusHomologyIso (B := D) n).inv.app (T.obj (F.obj X)) ≫
        HD.map (stalkDerivedApp T n (F.obj X)) ≫
        (exactHomologyIso T n).hom.app (S.obj (F.obj X)) =
      T.map s.inv := by
    apply (cancel_mono (T.map s.hom)).1
    have e : (rightDerivedStalkHomologyIso T n).inv.app (F.obj X) =
        hd ≫ HD.map (stalkDerivedApp T n (F.obj X)) :=
      stalkDerivedApp_homology_normalization T n (F.obj X)
    change (hd ≫ HD.map (stalkDerivedApp T n (F.obj X)) ≫ _) ≫ _ = _
    simp only [Category.assoc]
    rw [hs, ← Category.assoc, ← e]
    rw [Iso.inv_hom_id_app, ← T.map_comp, s.inv_hom_id, T.map_id]
    rfl
  rw [reassoc_of% hstalk, T.map_comp]

/-- Exact restriction of coefficients preserves the normalized column edge. -/
private theorem columnPostcompose (n : ℤ) :
    derivedTruncationEdge (F ⋙ T) n =
      hyperPostcomposeValue F T n ≫ whiskerRight (derivedTruncationEdge F n) T := by
  let G := F ⋙ T
  let a := hyperPostcomposeValue F T n ≫ whiskerRight (derivedTruncationEdge F n) T
  have eq := ColumnTruncation.edge_comp_of_stalk G G (columnTruncation G n)
    (canonicalRightZeroIso G) (𝟙 G) a (fun X => by
      let S := DerivedCategory.Plus.singleFunctor B n
      let d := (rightDerivedStalkHomologyIso G n).app X
      apply (cancel_epi d.inv).1
      change d.inv ≫ ((hyperPostcomposeValue F T n).app (S.obj X) ≫
        T.map ((derivedTruncationEdge F n).app (S.obj X))) = _
      have hcomp : d.inv ≫ (hyperPostcomposeValue F T n).app (S.obj X) =
        T.map ((rightDerivedStalkHomologyIso F n).inv.app X) := hyperPostcompose_stalk F T n X
      rw [← Category.assoc, hcomp, ← T.map_comp, derivedTruncationEdge_app_stalk]
      simp [d, G, rightDerivedStalkHomologyIso, singlePlusHomologyIso])
  rw [whiskerLeft_id', Category.comp_id] at eq
  exact eq

end ExactPostcomposition

private theorem hyperRestrictionColumn {Y : Scheme.{u}} {U V : Y.Opens}
    (h : V ≤ U) (n : ℤ) :
    hyperRestrictionValue h n ≫
        whiskerRight (derivedTruncationEdge (sections V) n) (openScalars h) ≫
          (Functor.associator _ _ _).hom =
      derivedTruncationEdge (sections U) n ≫
        whiskerLeft (DerivedCategory.Plus.homologyFunctor Y.Modules n) (sectionsRestriction h) := by
  let F := sections V
  let T := openScalars h
  let σ := sectionsRestriction h
  have hc := columnPostcompose F T n
  have ha :
      derivedTruncationEdge (F ⋙ T) n =
        hyperPostcomposeValue F T n ≫ whiskerRight (derivedTruncationEdge F n) T ≫
          (Functor.associator _ _ _).hom := by
    rw [hc]
    ext K
    simp
  have hn := derivedColumn_natural (sections U) (F ⋙ T) σ n
  rw [ha] at hn
  exact (Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans hn.symm)

section EdgeFactors

variable {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens)
local notation "D" => Scheme.Modules.pushforward f
local notation "G" => sections U

private theorem rowEdgeFactor (L : Package D G) (M : X.Modules) (n : ℕ) :
    (rowEdgeValue f U L n).app M =
      (cohomologyModelIso U n).inv.app (Functor.obj D M) ≫
        (hyperValue U n).map ((stalkToDerived D).app M) ≫
        (iteratedAbutmentIso f U L n).hom.app M := by
  simp only [rowEdgeValue, derivedFirstEdge, iteratedAbutmentIso, Iso.trans_hom,
    NatTrans.comp_app, whiskerLeft_app, whiskerRight_app, isoWhiskerRight_hom,
    isoWhiskerLeft_inv, isoWhiskerLeft_hom, Category.assoc, cohomologyModelIso]
  rfl

private theorem columnTruncationEdge (L : Package D G) (E : ObjectEdges D G L) (n : ℕ) :
    (E.truncation n).edge G E.degreeZero = derivedTruncationEdge G (n : ℤ) := by
  have hz : E.degreeZero = canonicalRightZeroIso G := by
    have h : E.degreeZero.symm = (canonicalRightZeroIso G).symm :=
      Iso.ext E.degreeZero_hom
    exact congrArg Iso.symm h
  rw [hz]
  have he := ColumnTruncation.edge_comp_of_stalk G G (E.truncation n)
    (canonicalRightZeroIso G) (𝟙 G) (derivedTruncationEdge G (n : ℤ)) (fun M => by
      rw [derivedTruncationEdge_app_stalk]
      simp [rightDerivedStalkHomologyIso, singlePlusHomologyIso])
  simpa only [whiskerLeft_id', Category.comp_id] using he

private theorem columnEdgeFactor (L : Package D G) (E : ObjectEdges D G L)
    (M : X.Modules) (n : ℕ) :
    (columnEdgeValue f U L E n).app M =
      (iteratedAbutmentIso f U L n).inv.app M ≫
        (derivedTruncationEdge G (n : ℤ)).app ((Functor.rightDerivedFunctorPlus D).obj
          ((DerivedCategory.Plus.singleFunctor X.Modules 0).obj M)) ≫
        (sections U).map ((higherDirectImageModelIso f n).hom.app M) := by
  simp only [columnEdgeValue, classicalColumn, columnTruncationEdge f U L E,
    iteratedAbutmentIso, Iso.trans_inv, NatTrans.comp_app, whiskerLeft_app, whiskerRight_app,
    isoWhiskerRight_hom, isoWhiskerRight_inv, Iso.symm_inv, isoWhiskerLeft_inv,
    Category.assoc, higherDirectImageModelIso, asIso_hom]
  rfl

end EdgeFactors

@[reassoc]
private theorem mapIsoCancel {A B : Type*} [Category* A] [Category* B]
    (F : A ⥤ B) {a b : A} (e : a ≅ b) :
    F.map e.hom ≫ F.map e.inv = 𝟙 (F.obj a) := by
  rw [← F.map_comp, e.hom_inv_id, F.map_id]

theorem edgeRestriction : edgeRestrictionType.{u} := by
  intro X Y f U V h L L' E E' M n
  let D := Scheme.Modules.pushforward f
  let S := DerivedCategory.Plus.singleFunctor X.Modules 0
  let K := D.rightDerivedFunctorPlus.obj (S.obj M)
  let r := hyperRestrictionValue h (n : ℤ)
  constructor
  · rw [rowEdgeFactor, rowEdgeFactor]
    have hr := r.naturality ((stalkToDerived D).app M)
    simp only [Functor.comp_map] at hr
    simp only [abutmentRestrictionValue, stalkRestrictionValue, NatTrans.comp_app,
      whiskerLeft_app, whiskerRight_app, isoWhiskerRight_hom, Category.assoc,
      Iso.hom_inv_id_app_assoc, Functor.map_comp]
    simp only [cohomologyModelIso]
    dsimp only [D, r] at hr
    erw [reassoc_of% hr]
    erw [mapIsoCancel_assoc (openScalars h) ((natRightDerivedIso (sections V) n).app (D.obj M))]
  · rw [columnEdgeFactor, columnEdgeFactor]
    have hr := congrArg (fun τ => τ.app K) (hyperRestrictionColumn h (n : ℤ))
    simp only [NatTrans.comp_app, whiskerLeft_app, whiskerRight_app,
      associator_hom_app, Category.comp_id] at hr
    simp only [abutmentRestrictionValue, NatTrans.comp_app, whiskerLeft_app,
      whiskerRight_app, isoWhiskerRight_hom, Category.assoc, Functor.map_comp]
    erw [mapIsoCancel_assoc (openScalars h) ((iteratedAbutmentIso f V L' n).app M)]
    erw [reassoc_of% hr]
    have hn := (sectionsRestriction h).naturality ((higherDirectImageModelIso f n).hom.app M)
    simp only [Functor.comp_map] at hn
    erw [hn]
    rfl

end EdgeNaturality

end SchemeFoundations.AcyclicPushforwardCohomology
