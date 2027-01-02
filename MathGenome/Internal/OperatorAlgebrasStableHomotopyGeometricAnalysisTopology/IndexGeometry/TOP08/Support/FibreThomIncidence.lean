import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.FibreThomIncidence
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FibreThomNormalForm
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FibreThomDiskDegree

noncomputable section
open CategoryTheory JointGeometry.Spectra.Specs P202.Cellular
open JointTopology.CellComparison KTheoryFoundations.EquivariantPrismChainsSpec
open scoped Classical
namespace IndexGeometry.TOP08.CellPages
open ThomFamily FibreEvaluationSpec FibreThomTower
open ThomIncidence ThomIncidence.NormalDisk ThomIncidence.Skeleton
universe u

private lemma singleInCoordinates {ι : Type u} [DecidableEq ι]
    {A : ι → Type u} [∀ i, AddCommGroup (A i)] {G : Type u} [AddCommGroup G]
    (d : ∀ i, A i ≃+ G) (j : ι) (z : G) :
    (AddEquiv.piCongrRight d).symm (Pi.single j z) = Pi.single j ((d j).symm z) := by
  funext i
  change (d i).symm ((Pi.single j z : ι → G) i) = _
  by_cases h : i = j
  · subst i
    rw [Pi.single_eq_same, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, map_zero]

/-- Each matching disk contributes its signed coefficient in the parallel frame. -/
private lemma framedSum (O : Operations.{u}) {X V : TopCat.{u}} [CWStructure X]
    (q : C(V,X)) (l : ℕ) (b : ℤ) (N : Coordinates (thomAt O q l b))
    (hN : thomTransport O q l b N)
    {η : ∀ n, JointTopology.Homotopy.HAttachBoundary.Ori n} {n : ℕ}
    {j : CellAt X (n+1)} {c : CellAt X n} (E : NormalEntry O q l b η n j c)
    (z : thomAt O q l b (point _ j)) :
    localFrame O q l b N (point n c)
      (∑ i, if e : E.A.c i = c.val then
        E.w i • induced O (ptMap (E.square i e).map) (b+l).toNat (-(b+l)).toNat z else 0) =
      (∑ i, if E.A.c i = c.val then E.w i else 0) • localFrame O q l b N (point _ j) z := by
  rw [map_sum, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro i _
  by_cases e : E.A.c i = c.val
  · rw [dite_eq_left e, ite_eq_left e, map_zsmul]
    exact congrArg (E.w i • ·) (frameTransport O q l b N hN (E.path i e)
      (E.square i e) (E.along i e) z)
  · rw [dite_eq_right e, ite_eq_right e, map_zero, zero_smul]

/-- In the cellwise parallel coordinates the first Thom differential has
the incidence coefficients of the given oriented cellular bases. -/
theorem prove_thomIncidence : thomIncidence.{u} := by
  intro O P L X U V _ _ p q k l hp hq op oq ω B hB b R N hN
  obtain ⟨η, e, hη, he⟩ :=
    prove_normalForm O P L p q k l hp hq op oq ω B hB b R N hN
  obtain ⟨shift, hs⟩ :=
    prove_diskDegree O P L p q k l hp hq op oq ω B hB b R N hN η hη
  let d (n : ℕ) (i : CellAt X n) : K q O l b n (point n i) ≃+ N.constant :=
    (shift n i).trans (localFrame O q l b N (point n i))
  refine ⟨fun n => (e n).trans (AddEquiv.piCongrRight (d n)), ?_⟩
  intro n c j z
  obtain ⟨E, hw, h⟩ := he n j c
  let x := (d (n+1) j).symm z
  have entry := E.injective ((h x).trans (hs n j c E x))
  rw [AddEquiv.symm_trans_apply, singleInCoordinates]
  change localFrame O q l b N (point n c) (shift n c
    (e n (chFirst R.couple b n ((e (n+1)).symm (Pi.single j x))) c)) = _
  rw [entry, AddEquiv.apply_symm_apply, framedSum O q l b N hN E, hw]
  exact congrArg (fun y => (B n).repr
    (((CCell (emptyPair X)).d (n+1) n).hom (B (n+1) j)) c • y)
    ((d (n+1) j).apply_symm_apply z)

end IndexGeometry.TOP08.CellPages
