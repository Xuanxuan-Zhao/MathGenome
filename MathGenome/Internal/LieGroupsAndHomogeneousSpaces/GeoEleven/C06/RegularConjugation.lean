import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.RegularConjugation
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.ConjugationRootProduct
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.RegularConjugationFibers
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.CriticalValuesNull
import Batteries.Tactic.OpenPrivate

open Function MeasureTheory Module
open scoped ContDiff Manifold

namespace GeoEleven.RegularConjugation

open Specs.GeoEleven.RegularConjugation
open Specs.GeoEleven.RegularConjugationFibers
open Specs.GeoEleven.ConjugationDifferential (conjugationMapValue)
open Specs.GeoEleven.DensityDefs Specs.GeoEleven.DensityMeasure
open Specs.GeoEleven.ClosedDirections (directionsValue)
open Specs.GeoEleven.Adjoint (adjointLinearValue)
open AN06.Groups.Haar (compactHaar)
open GeoEleven.RegularConjugationFibers (directions_centralizer preimage_regularValues regularFiber_card)
open GeoEleven.C06.HaarProbability (eq_compactHaar_iff)

open private range_subtype_eq_directions mem_fixedSpace torus_le_centralizer
  from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.RegularConjugationFibers
open private det_quotient_sub_ne_zero from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.ConjugationJacobian
open private productDensity_smooth_positive from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.WeilIntegration

local instance (priority := 10000) {X : Type*} [TopologicalSpace X] : MeasurableSpace X :=
  borel X
local instance (priority := 10000) {X : Type*} [TopologicalSpace X] : BorelSpace X := ⟨rfl⟩

set_option linter.style.haveILetI false

private theorem exists_oppositePairRepresentatives {X : Type*} [InvolutiveNeg X]
    (R : Finset X) (hR : ∀ x ∈ R, -x ∈ R ∧ -x ≠ x) :
    ∃ P : Finset X, P ⊆ R ∧ ∀ x ∈ R, x ∈ P ↔ -x ∉ P := by
  classical
  obtain ⟨order, _⟩ := exists_wellFoundedLT X
  letI := order
  refine ⟨R.filter (fun x => x < -x), Finset.filter_subset _ _, ?_⟩
  intro x hx
  rw [Finset.mem_filter, Finset.mem_filter, and_iff_right hx, and_iff_right (hR x hx).1,
    neg_neg, not_lt]
  exact lt_iff_le_and_ne.trans (and_iff_left (hR x hx).2.symm)

set_option maxHeartbeats 900000 in
theorem regularConjugation : regularConjugationType := by
  classical
  intro E G _ _ _ _ _ _ _ _ _ _ _ _ T hT
  let I := 𝓘(ℝ, E)
  letI := topologicalGroup_of_lieGroup (G := G) I ∞
  letI : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace E G
  have hclosed : IsClosed (T : Set G) := hT.1.1.isClosed
  letI : LocallyCompactSpace T := hclosed.locallyCompactSpace
  obtain ⟨ht2, hsc, A, B, hAB, cT, cQ, mT, lT, mQ, hi, hp, hq, hdim, ρ, hA, hρ,
    F, cR, lR, hEmb, σ, hσ, R, hR, hopp, hproduct⟩ :=
    ConjugationRootProduct.conjugationRootProduct (E := E) T hT
  letI := ht2
  letI := hsc
  letI := cT
  letI := cQ
  letI := mT
  letI := lT
  letI := mQ
  letI : CompactSpace T := isCompact_iff_compactSpace.mp hT.1.1
  letI : SecondCountableTopology T := hi.2.secondCountableTopology
  let J := 𝓘(ℝ, A)
  let Q := 𝓘(ℝ, B)
  let q := conjugationMapValue T hT
  let p := Q.prod J
  letI : ChartedSpace (B × A) ((G ⧸ T) × T) :=
    inferInstanceAs (ChartedSpace (ModelProd B A) ((G ⧸ T) × T))
  letI : IsManifold 𝓘(ℝ, B × A) ∞ ((G ⧸ T) × T) := by
    rw [modelWithCornersSelf_prod]
    exact IsManifold.prod (I := Q) (I' := J) (G ⧸ T) T
  have hmodel : 𝓘(ℝ, B × A) = p := modelWithCornersSelf_prod
  have hqs : ContMDiff 𝓘(ℝ, B × A) I ∞ q := hmodel.symm ▸ hq
  have hAdir : (A : Set E) = directionsValue (E := E) T :=
    (congrArg (fun S : Submodule ℝ E => (S : Set E)) hA).symm.trans
      (range_subtype_eq_directions (F := A) hclosed hi)
  have hfix (t : T) (X : E) (hX : X ∈ A) : adjointLinearValue (t : G) X = X := by
    apply (mem_fixedSpace (t : G) X).mp
    change X ∈ (fixedSpace (E := E) (t : G) : Set E)
    rw [← directions_centralizer]
    have hx : X ∈ directionsValue (E := E) T := hAdir ▸ hX
    exact fun s => torus_le_centralizer hT.1 t (hx s)
  obtain ⟨m, hmL, hmR⟩ := C06.BiInvariantMetric.exists_biInvariantMetric (E := E) (G := G)
  have hInv := (C06.BiInvariantMetric.rightInvariant_iff_adInvariant m hmL).mp hmR
  let det (t : T) := |((LinearMap.id : (E ⧸ A) →ₗ[ℝ] (E ⧸ A)) - (ρ t).toLinearMap).det|
  have hdet (t : T) : det t ≠ 0 ↔ t ∈ regularTorus (E := E) T := by
    refine (det_quotient_sub_ne_zero A _ _ (hρ t) (hfix t)
      (m.inner (1 : G)) (m.pos 1) (hInv (t : G))).trans ?_
    change fixedSpace (E := E) (t : G) = A ↔
      (fixedSpace (E := E) (t : G) : Set E) = directionsValue (E := E) T
    rw [← hAdir]
    exact ⟨congrArg SetLike.coe, fun h => SetLike.coe_injective h⟩
  obtain ⟨P, hP, hselect⟩ := exists_oppositePairRepresentatives R hopp
  obtain ⟨hPr, hProb⟩ := hproduct P hP hselect
  have hHaarG := (eq_compactHaar_iff (compactHaar G)).mp rfl
  have hHaarT := (eq_compactHaar_iff (compactHaar T)).mp rfl
  obtain ⟨dG, dT, dQ, dP, _, hGp, _, hTs, hTp, _, hQs, hQp, _, hprod, hJ⟩ :=
    hProb _ _ hHaarG.1 hHaarT.1 hHaarG.2 hHaarT.2
  have hPp : PositiveFieldValue p dP := by
    have hp' := (productDensity_smooth_positive T dQ dT hQs hTs hQp hTp).2
    intro z ι _ b
    rw [hprod z b]
    exact hp' z b
  have hinj (z : (G ⧸ T) × T) :
      Injective (mfderiv p I q z) ↔ z.2 ∈ regularTorus (E := E) T := by
    have hzero := absJacobian_eq_zero_iff hdim q dP dG hPp hGp z
    rw [(hJ z).trans (hPr z.2).symm] at hzero
    exact ((not_congr hzero).trans not_not).symm.trans (hdet z.2)
  have hlocal (z : (G ⧸ T) × T) :
      IsLocalDiffeomorphAt p I ∞ q z ↔ z.2 ∈ regularTorus (E := E) T := by
    rw [← hinj z]
    constructor
    · intro hl
      exact (hl.mfderivToContinuousLinearEquiv (by simp)).injective
    · intro hz
      have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim
        (f := (mfderiv p I q z).toLinearMap)).mp hz
      have hb : Bijective (mfderiv p I q z) := ⟨hz, hs⟩
      rw [← hmodel] at hb ⊢
      exact (localInverse hqs hb).choose
  have himage (z : (G ⧸ T) × T) :
      Injective (mfderiv p I q z) ↔ q z ∈ regularValues (E := E) T := by
    rw [hinj z]
    change z.2 ∈ regularTorus (E := E) T ↔ z ∈ q ⁻¹' regularValues (E := E) T
    rw [preimage_regularValues (E := E) T hT]
    exact ⟨fun hz => ⟨Set.mem_univ _, hz⟩, fun hz => hz.2⟩
  have hdimSum : finrank ℝ B + finrank ℝ A = finrank ℝ E :=
    (finrank_prod (R := ℝ) (M := B) (M' := A)).symm.trans hdim
  refine ⟨ht2, hsc, A, B, hAB, cT, cQ, mT, lT, mQ, hi, hp, hq, hdim, ρ, hA, hρ,
    hdimSum, hAdir, hlocal, himage,
    regularFiber_card (E := E) T hT, F, cR, lR, hEmb, σ, hσ, R, hR, hopp,
    ⟨P, hP, hselect⟩, ?_⟩
  intro P' hP' hselect'
  obtain ⟨hdet', hmeasure⟩ := hproduct P' hP' hselect'
  refine ⟨hdet', ?_⟩
  intro μG μT hG hTμ hG1 hT1
  obtain ⟨uG, uT, uQ, uP, hGs, hGp', hGμ, hTs', hTp', hTμ', hQs', hQp', hQμ, huP, hJ'⟩ :=
    hmeasure μG μT hG hTμ hG1 hT1
  refine ⟨uG, uT, uQ, uP, hGs, hGp', hGμ, hTs', hTp', hTμ', hQs', hQp', hQμ, huP, hJ', ?_⟩
  change μG (q '' {z | ¬ Injective (mfderiv p I q z)}) = 0
  rw [← hmodel]
  exact criticalValues_null hdim q hqs uG μG hGμ

end GeoEleven.RegularConjugation
