import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.FormAverageHomotopy
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.InvariantCohomology
import Batteries.Tactic.OpenPrivate

open MeasureTheory
open scoped ContDiff Manifold

namespace GeoEleven.InvariantCohomology

open Specs.GeoEleven.DeRhamAlgebra Specs.GeoEleven.FormAverage
open Specs.GeoEleven.FormAverageHomotopy Specs.GeoEleven.InvariantCohomology

open private quotientMap quotient_mk_surj from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.DeRhamAlgebra

noncomputable section

variable {E F H G M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [Group G] [TopologicalSpace G] [ChartedSpace E G]
  [T2Space G] [CompactSpace G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [MeasurableSpace G] [BorelSpace G]
  [TopologicalSpace M] [ChartedSpace H M] [MulAction G M]
  {I : ModelWithCorners ℝ F H}
  {C : Construction I (actionMaps (M := M) G)}
  (A : ChainProjection (E := E) I C)

private def projectCycles (q : ℕ) : C.full.cycles q →ₗ[ℝ] C.invariant.cycles q :=
  ((A.project q).domRestrict (C.full.cycles q)).codRestrict (C.invariant.cycles q) fun α => by
    change C.invariant.d q (A.project q α.val) = 0
    rw [← A.chain, show C.full.d q α.val = 0 from α.property, map_zero]

private theorem projectCycles_boundary (q : ℕ) :
    C.full.boundaries q ≤ (C.invariant.boundaries q).comap (projectCycles A q) := by
  intro α hα
  change projectCycles A q α ∈ C.invariant.boundaries q
  cases q with
  | zero =>
    have h : α = 0 := hα
    rw [h, map_zero]
    exact Submodule.zero_mem _
  | succ q =>
    obtain ⟨β, hβ⟩ := hα
    refine ⟨A.project q β, Subtype.ext ?_⟩
    change C.invariant.d q (A.project q β) = A.project (q + 1) α.val
    rw [← A.chain]
    exact congrArg (fun z : C.full.cycles (q + 1) => A.project (q + 1) z.val) hβ

private def projectGrade (q : ℕ) : C.full.Cohomology q →ₗ[ℝ] C.invariant.Cohomology q :=
  @quotientMap ↥(C.full.cycles q) ↥(C.invariant.cycles q)
    (C.full.cycles q).addCommGroup (C.invariant.cycles q).addCommGroup
    (C.full.cycles q).module (C.invariant.cycles q).module
    (projectCycles A q) (C.full.boundaries q) (C.invariant.boundaries q)
    (projectCycles_boundary A q)

private theorem projectGrade_classOf {q : ℕ} (α : C.full.cycles q) :
    projectGrade A q (C.full.classOf α) = C.invariant.classOf (projectCycles A q α) := rfl

private theorem classOf_surjective {S : Set (M → M)} (D : FormComplex I S) (q : ℕ) :
    Function.Surjective (D.classOf (q := q)) :=
  @quotient_mk_surj ↥(D.cycles q) (D.cycles q).addCommGroup (D.cycles q).module
    (D.boundaries q)

private theorem quotientGrade_mk_eq {V : Type*} [AddCommGroup V] [Module ℝ V]
    (W : Submodule ℝ V) {x y : V} (h : x - y ∈ W) :
    QuotientGrade.mk W x = QuotientGrade.mk W y :=
  (Submodule.Quotient.eq W).2 h

private theorem projectGrade_leftInverse (q : ℕ) :
    Function.LeftInverse (projectGrade A q) (C.inclusion.grades q) := by
  intro x
  obtain ⟨α, rfl⟩ := classOf_surjective C.invariant q x
  obtain ⟨β, hβ, h⟩ := C.inclusion.grades_eq q α
  rw [h, projectGrade_classOf]
  apply congrArg C.invariant.classOf
  apply Subtype.ext
  change A.project q β.val = α.val
  rw [hβ, A.retract]

private theorem inclusion_project_class
    {K : ∀ q, C.full.forms (q + 1) →ₗ[ℝ] C.full.forms q}
    (hK : IsAveragingHomotopy C A K)
    {q : ℕ} (α β : C.full.cycles q)
    (hβ : β.val = C.inclusion.forms q (A.project q α.val)) :
    C.full.classOf β = C.full.classOf α := by
  have hclosed : C.full.d q α.val = 0 := α.property
  cases q with
  | zero =>
    have h := hK.1 α.val
    rw [hclosed, map_zero, ← hβ] at h
    exact congrArg C.full.classOf (Subtype.ext (sub_eq_zero.mp h.symm))
  | succ q =>
    have h := hK.2 q α.val
    rw [hclosed, map_zero, add_zero, ← hβ] at h
    have hexact : β - α ∈ C.full.boundaries (q + 1) :=
      ⟨K q α.val, Subtype.ext h⟩
    exact @quotientGrade_mk_eq ↥(C.full.cycles (q + 1))
      (C.full.cycles (q + 1)).addCommGroup (C.full.cycles (q + 1)).module
      (C.full.boundaries (q + 1)) β α hexact

private theorem projectGrade_rightInverse
    {K : ∀ q, C.full.forms (q + 1) →ₗ[ℝ] C.full.forms q}
    (hK : IsAveragingHomotopy C A K) (q : ℕ) :
    Function.RightInverse (projectGrade A q) (C.inclusion.grades q) := by
  intro x
  obtain ⟨α, rfl⟩ := classOf_surjective C.full q x
  rw [projectGrade_classOf]
  obtain ⟨β, hβ, h⟩ := C.inclusion.grades_eq q (projectCycles A q α)
  rw [h]
  exact inclusion_project_class A hK α β hβ

private theorem isInducedByAveraging
    {K : ∀ q, C.full.forms (q + 1) →ₗ[ℝ] C.full.forms q}
    (hK : IsAveragingHomotopy C A K) : IsInducedByAveraging C A := by
  let := C.invariantCohomology.gradedRing
  let := C.fullCohomology.gradedRing
  let := C.invariantCohomology.gradedAlgebra
  let := C.fullCohomology.gradedAlgebra
  let f := C.inclusion.algebraMap
  let g (q : ℕ) := (C.inclusion.grades q).toAddMonoidHom
  have hf : f.toAddMonoidHom = DirectSum.map g :=
    DirectSum.addHom_ext fun q x =>
      (C.inclusion.algebraMap_apply q x).trans (DirectSum.map_of g q x).symm
  have hbij : Function.Bijective f := by
    change Function.Bijective f.toAddMonoidHom
    rw [hf]
    exact ⟨(DirectSum.map_injective g).2 fun q => (projectGrade_leftInverse A q).injective,
      (DirectSum.map_surjective g).2 fun q => (projectGrade_rightInverse A hK q).surjective⟩
  let e := AlgEquiv.ofBijective f hbij
  refine ⟨e, rfl, fun q α => ⟨projectCycles A q α, rfl, ?_⟩⟩
  apply e.injective
  rw [AlgEquiv.apply_symm_apply]
  change DirectSum.of C.full.Cohomology q (C.full.classOf α) =
    C.inclusion.algebraMap (DirectSum.of C.invariant.Cohomology q
      (C.invariant.classOf (projectCycles A q α)))
  rw [C.inclusion.algebraMap_apply, ← projectGrade_classOf, projectGrade_rightInverse A hK q]

theorem exists_invariantCohomology : exists_invariantCohomologyType := by
  intro E F H G M _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ I hI hact C
  obtain ⟨A, K, hK⟩ := GeoEleven.FormAverageHomotopy.exists_averagingHomotopy hI hact C
  exact ⟨A, K, hK, isInducedByAveraging A hK⟩

theorem exists_invariantCohomology_boundaryless : exists_invariantCohomology_boundarylessType := by
  intro E F H G M _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ I _ _ _ C
  obtain ⟨A, K, hK⟩ := GeoEleven.FormAverageHomotopy.exists_averagingHomotopy_boundaryless (E := E) C
  exact ⟨A, K, hK, isInducedByAveraging A hK⟩

end

end GeoEleven.InvariantCohomology
