import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.AffineCoverCohomology
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AffineAcyclicity
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DiagonalCriteria
import MathGenome.Internal.LinearAlgebraicGroups.LinearAlgebraicGroups.Cohomology.OrderedCechComparison
import Batteries.Tactic.OpenPrivate

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open HomologicalComplex LinearAlgebraicGroups.Specs.OrderedCechComparison
open LinearAlgebraicGroups.OrderedCechComparison
open Specs.SchemeFoundations.AffineCoverCohomology
open scoped AlgebraicGeometry

universe u

namespace SchemeFoundations.AffineCoverCohomology

attribute [local instance] HasDerivedCategory.standard

def orderedCech : orderedCechType.{u} := orderedCechValue

/-- The two-open case is the affine base change of the closed diagonal. -/
private theorem affineInf {A : CommRingCat.{u}} {X : Scheme.{u}}
    (p : X ⟶ Spec A) [IsSeparated p] {U V : X.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) : IsAffineOpen (U ⊓ V) := by
  have : IsClosedImmersion (pullback.diagonal p) :=
    (SchemeFoundations.DiagonalCriteria.isSeparated_iff_closedImmersion_diagonal p).mp
      inferInstance
  exact (isAffineHom_diagonal_iff (f := p)).mp inferInstance ⊤ (isAffineOpen_top _) U (by simp)
    V (by simp) hU hV

private theorem affineNonemptyFiniteInf {A : CommRingCat.{u}} {X : Scheme.{u}}
    (p : X ⟶ Spec A) [IsSeparated p] (n : ℕ) (V : Fin (n + 1) → X.Opens)
    (hV : ∀ j, IsAffineOpen (V j)) : IsAffineOpen (⨅ j, V j) := by
  induction n with
  | zero =>
    have h : (⨅ j, V j) = V 0 := by
      refine le_antisymm (iInf_le V 0) (le_iInf fun j => ?_)
      rw [Fin.eq_zero j]
    rw [h]
    exact hV 0
  | succ n ih =>
    have h : (⨅ j, V j) = V 0 ⊓ (⨅ j : Fin (n + 1), V j.succ) := by
      refine le_antisymm (le_inf (iInf_le V 0) (le_iInf fun j => iInf_le V j.succ)) ?_
      apply le_iInf
      intro j
      refine Fin.cases ?_ (fun k => ?_) j
      · exact inf_le_left
      · exact inf_le_right.trans (iInf_le (fun i : Fin (n + 1) => V i.succ) k)
    rw [h]
    exact affineInf p (hV 0) (ih (fun j => V j.succ) (fun j => hV j.succ))

theorem affineIntersections : affineIntersectionsType.{u} := by
  intro A X p _ J _ U hU n e
  exact affineNonemptyFiniteInf p n (fun j => U (e j)) (fun j => hU (e j))

theorem cechBounded : cechBoundedType.{u} := by
  intro A X p J _ _ U F n hn
  let C := (orderedCechValue p U).obj F
  change IsZero ((C.extend intEmbedding).X n)
  by_cases h : n < 0
  · exact C.isZero_extend_X intEmbedding n
      ((ComplexShape.notMem_range_embeddingUpIntGE_iff 0 n).2 h)
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (Int.le_of_not_gt h)
    have hk : Fintype.card J ≤ k := by omega
    exact (isZero_sheafCech_X_of_card_le (X := Over.mk p) U F k hk).of_iso
      (C.extendXIso intEmbedding (show intEmbedding.f k = (k : ℤ) by simp [intEmbedding]))

private theorem intersectionAcyclic {A : CommRingCat.{u}} {X : Scheme.{u}}
    (p : X ⟶ Spec A) {J : Type u} [LinearOrder J] {U : J → X.Opens}
    (hU : AffineIntersections U) (F : X.Modules) [F.IsQuasicoherent] :
    IntersectionAcyclic (X := Over.mk p) U F := by
  intro k e q hq
  exact (LinearAlgebraicGroups.Cohomology.affineOpenAcyclicity X _ (hU k e) F q hq).1

open AdvancedHomologicalAlgebra.CechToCohomology (intComputationDerivedIso plusStalk mapExtendIso)
open Specs.SchemeFoundations.DerivedSchemeSections (stalkLocalization derivedBaseSectionsValue)
open SchemeFoundations.DerivedSchemeSections (sections baseScalars)

set_option backward.isDefEq.respectTransparency false in
private def sectionModelIso {A : CommRingCat.{u}} {X : Scheme.{u}}
    (p : X ⟶ Spec A) {F : X.Modules} (I : InjectiveResolution F) :
    DerivedCategory.Q.obj (sectionModel p I) ≅ derivedGlobalSections p F := by
  let E := sectionsFunctor (Over.mk p)
  let K : CochainComplex.Plus X.Modules := ⟨I.cocomplex.extend intEmbedding, 0, inferInstance⟩
  let s := extendSingleIso intEmbedding F (0 : ℕ) (0 : ℤ) (by simp [intEmbedding])
  let η : plusStalk F ⟶ K :=
    (CochainComplex.plus X.Modules).homMk (s.inv ≫ extendMap I.ι intEmbedding)
  have hη : QuasiIso η.hom := by
    change QuasiIso (s.inv ≫ extendMap I.ι intEmbedding)
    infer_instance
  have hK (n : ℤ) : Injective (K.obj.X n) := by
    by_cases hn : n < 0
    · exact (CochainComplex.isZero_of_isStrictlyGE K.obj 0 n hn).injective
    · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le (Int.le_of_not_gt hn)
      exact Injective.of_iso
        ((I.cocomplex.extendXIso intEmbedding (show intEmbedding.f j = (j : ℤ) by
          simp [intEmbedding])).symm) (I.injective j)
  let d := intComputationDerivedIso E F K η hη hK
  let e := (stalkLocalization X.Modules).app F
  let c := mapExtendIso E I.cocomplex intEmbedding
  have hE : E.rightDerivedFunctorPlus = derivedBaseSectionsValue p ⊤ := by
    change E.rightDerivedFunctorPlus =
      (sections (⊤ : X.Opens) ⋙ baseScalars p ⊤).rightDerivedFunctorPlus
    congr 1
    exact sectionsFunctor_eq p
  exact DerivedCategory.Q.mapIso c.symm ≪≫
    ((DerivedCategory.Plus.QCompιIso (ModuleCat.{u} A)).app
      (E.mapCochainComplexPlus.obj K)).symm ≪≫
    DerivedCategory.Plus.ι.mapIso
      (d.symm ≪≫ E.rightDerivedFunctorPlus.mapIso e.symm ≪≫
        eqToIso (congrArg (fun f => f.obj ((DerivedCategory.Plus.singleFunctor X.Modules 0).obj F)) hE))

open private resolutionAugmentations resolutionComparison_hom_comp
  orderedCechComparisonIso_eq resolutionComparison_coefficients
  rowAxis_f_assoc columnAxis_f_assoc
  ResolutionAugmentations.a ResolutionAugmentations.b
  ResolutionAugmentations.quasiIso_a ResolutionAugmentations.quasiIso_b
  ResolutionAugmentations.row_components ResolutionAugmentations.column_components
  from MathGenome.Internal.LinearAlgebraicGroups.LinearAlgebraicGroups.Cohomology.OrderedCechComparison

set_option backward.isDefEq.respectTransparency false in
private theorem orderedComparison_naturality
    {R : Type u} [CommRing R] (S : SchemeOverRing R)
    {J : Type u} [LinearOrder J] [Fintype J] (U : J → S.left.Opens)
    (hU : (⨆ i, U i) = ⊤) {F G : S.left.Modules} (f : F ⟶ G)
    (hF : IntersectionAcyclic U F) (hG : IntersectionAcyclic U G) (q : ℕ) :
    (cohomology S q).map f ≫ (orderedCechComparisonIso S U hU G hG q).hom =
      (orderedCechComparisonIso S U hU F hF q).hom ≫
        homologyMap ((sheafCechFunctor U).map f) q :=
  resolutionComparison_coefficients U (injectiveResolution F) (injectiveResolution G)
    (resolutionAugmentations U (injectiveResolution F) hU hF)
    (resolutionAugmentations U (injectiveResolution G) hU hG) f q

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
theorem affineCoverComparison : affineCoverComparisonType.{u} := by
  intro A X p J _ _ U hU hAff
  let S := Over.mk p
  let h (F : X.Modules) (hF : F.IsQuasicoherent) :
      IntersectionAcyclic (X := S) U F := by
    have := hF
    exact intersectionAcyclic p hAff F
  let cmp (F : X.Modules) (hF : F.IsQuasicoherent) (q : ℕ) :=
    orderedCechComparisonIso S U hU F (h F hF) q
  let e (F : X.Modules) (hF : F.IsQuasicoherent) (q : ℕ) :=
    ((sectionCohomologyIso p q).symm.app F) ≪≫ cmp F hF q
  refine ⟨e, ?_, ?_⟩
  · intro F G hF hG f q
    have hc := orderedComparison_naturality (Over.mk p) U hU f (h F hF) (h G hG) q
    simp only [e, Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Category.assoc,
      (sectionCohomologyIso p q).inv.naturality_assoc, cmp, orderedCechValue, S, hc]
  · intro F hF I
    let M := resolutionAugmentations (X := S) U I hU (h F hF)
    let a := ResolutionAugmentations.a M
    let b := ResolutionAugmentations.b M
    have ha := ResolutionAugmentations.quasiIso_a M
    have hb := ResolutionAugmentations.quasiIso_b M
    refine ⟨a, b, ha, hb, ?_, ?_, ?_, ?_⟩
    · intro q
      rw [ResolutionAugmentations.row_components M (q : ℤ), ← rowAxis_f_assoc (X := S) U I q]
      simp only [Iso.hom_inv_id_assoc]
    · intro k
      refine (ResolutionAugmentations.column_components M (k : ℤ)).trans ?_
      have hm := columnAxis_f_assoc (X := S) U I k
        ((doubleComponentIso (resolutionDouble (X := S) U I.cocomplex) k 0).inv ≫
          (extendDouble (resolutionDouble (X := S) U I.cocomplex)).ιTotal
            (.up ℤ) (k : ℤ) 0 (k : ℤ) (add_zero _))
      simpa only [Iso.hom_inv_id_assoc, coefficientComplexAugmentation, orderedCechValue]
        using! hm
    · intro q
      have he := orderedCechComparisonIso_eq S U hU F (h F hF) I q
      dsimp only [e, cmp]
      rw [he]
      simpa only [Iso.app_hom, Iso.symm_hom, Iso.trans_hom, Category.assoc, orderedCechValue]
        using!
        congrArg ((sectionCohomologyIso p q).inv.app F ≫ ·)
          (resolutionComparison_hom_comp (X := S) U I M q)
    · let s := sectionModelIso p I
      have : IsIso (DerivedCategory.Q.map a) :=
        (DerivedCategory.isIso_Q_map_iff_quasiIso (ModuleCat.{u} A) a).2 ha
      have : IsIso (DerivedCategory.Q.map b) :=
        (DerivedCategory.isIso_Q_map_iff_quasiIso (ModuleCat.{u} A) b).2 hb
      refine ⟨s, asIso (DerivedCategory.Q.map b) ≪≫
        (asIso (DerivedCategory.Q.map a)).symm ≪≫ s, ?_⟩
      simp

theorem separatedCoverComparison : separatedCoverComparisonType.{u} := by
  intro A X p _ J _ _ U hU hAff
  exact affineCoverComparison p U hU (affineIntersections p U hAff)

end SchemeFoundations.AffineCoverCohomology
