import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.HeatCoordinateConnection
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SymbolRules

noncomputable section
open scoped Manifold
open Filter Topology Bundle VectorField
namespace IndexGeometry.GEO12.HeatCoordinateConnection
open Geometry SymbolRules
variable {M : Manifold}
set_option backward.isDefEq.respectTransparency false

theorem coord_eq (x : M) (i : Fin M.dim) (y : M) (hy : y ∈ chartDomain x) :
    coordField x i y = chartBasis x y i := by
  have hc := hy
  rw [chartDomain, extChartAt_source] at hc
  have hb : y ∈ (trivializationAt (Model M) (TangentSpace M.model) x).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]
    exact hc
  unfold chartBasis
  simp only [dite_eq_left hb, Module.Basis.map_apply, Pi.basisFun_apply]
  change coordField x i y =
    ((trivializationAt (Model M) (TangentSpace M.model) x).continuousLinearEquivAt ℝ y hb).symm
      (Pi.single i 1)
  rw [Trivialization.symm_continuousLinearEquivAt_eq (R := ℝ) _ hb,
    TangentBundle.symmL_trivializationAt hc]
  unfold coordField extend components
  rw [mfderiv_extChartAt_self, ContinuousLinearMap.inverse_eq
    (mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm' hy)
    (mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' hy)]
  simp only [basis, Module.Basis.map_apply, Pi.basisFun_apply]
  rfl

theorem center (x : M) (i : Fin M.dim) : chartBasis x x i = basis x i := by
  rw [← coord_eq x i x (mem_extChartAt_source x)]
  unfold coordField extend components
  rw [mfderiv_extChartAt_self, ContinuousLinearMap.inverse_id]
  rfl

private theorem constantComponents (hM : Closed M) (x : M) (i : Fin M.dim) :
    mpullbackWithin 𝓘(ℝ, Model M) M.model (extChartAt M.model x).symm
      (coordField x i) (Set.range M.model) =ᶠ[𝓝 (extChartAt M.model x x)]
      (fun _ => (Pi.single i 1 : Model M)) := by
  filter_upwards [chartTarget hM (show x ∈ chartDomain x from mem_extChartAt_source x)] with z hz
  rw [mpullbackWithin_apply]
  unfold coordField extend components
  rw [← (isInvertible_mfderivWithin_extChartAt_symm hz).inverse_comp_apply_of_right,
    mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm hz,
    ContinuousLinearMap.inverse_id, mfderiv_extChartAt_self]
  simp only [basis, Module.Basis.map_apply, Pi.basisFun_apply]
  rfl

theorem bracket_zero (hM : Closed M) (x : M) (i j : Fin M.dim) :
    bracket (coordField x i) (coordField x j) x = 0 := by
  unfold bracket mlieBracket
  rw [mlieBracketWithin_apply,
    (constantComponents hM x i).lieBracketWithin_vectorField_eq_nhds (constantComponents hM x j)]
  rw [mfderiv_extChartAt_self, ContinuousLinearMap.inverse_id]
  simp [lieBracketWithin]
  rfl

private theorem scalarDerivative (hM : Closed M) (x : M) (i : Fin M.dim) (u : M → ℝ) :
    d u x (basis x i) = part x i u x := by
  have hx : x ∈ chartDomain x := mem_extChartAt_source x
  have hr : Set.range M.model ∈ 𝓝 (extChartAt M.model x x) :=
    Filter.mem_of_superset (chartTarget hM hx) (extChartAt_target_subset_range x)
  unfold d part mfderiv
  split
  · rw [fderivWithin_of_mem_nhds hr]
    simp only [basis, Module.Basis.map_apply, Pi.basisFun_apply]
    rfl
  · rename_i hn
    have hnd : ¬ DifferentiableAt ℝ (u ∘ (extChartAt M.model x).symm)
        (extChartAt M.model x x) := by
      intro hd
      apply hn
      rw [mdifferentiableAt_iff]
      constructor
      · apply (hd.continuousAt.comp (continuousAt_extChartAt (I := M.model) x)).congr_of_eventuallyEq
        filter_upwards [extChartAt_source_mem_nhds (I := M.model) x] with y hy
        simp only [Function.comp_apply, (extChartAt M.model x).left_inv hy]
      · exact hd.differentiableWithinAt
    rw [fderiv_zero_of_not_differentiableAt hnd]
    rfl

private theorem metricDerivative (hM : Closed M) (g : RiemannianMetric M)
    (x : M) (i j k : Fin M.dim) :
    d (fun y => g.g y (coordField x j y) (coordField x k y)) x (basis x i) =
      part x i (fun y => gram g y (chartBasis x y) j k) x := by
  rw [scalarDerivative hM]
  unfold part
  have he : (fun y => g.g y (coordField x j y) (coordField x k y)) ∘ (extChartAt M.model x).symm
      =ᶠ[𝓝 (extChartAt M.model x x)]
        (fun y => gram g y (chartBasis x y) j k) ∘ (extChartAt M.model x).symm := by
    filter_upwards [chartTarget hM (show x ∈ chartDomain x from mem_extChartAt_source x)] with z hz
    have hy := (extChartAt M.model x).map_target hz
    simp only [Function.comp_apply, coord_eq x j _ hy, coord_eq x k _ hy]
    rfl
  rw [he.fderiv_eq]

private theorem koszulCoordinates (hM : Closed M) (g : RiemannianMetric M)
    (x : M) (j k l : Fin M.dim) :
    koszul g (coordField x k) x (basis x j) (basis x l) =
      (part x j (fun y => gram g y (chartBasis x y) k l) x +
       part x k (fun y => gram g y (chartBasis x y) l j) x -
       part x l (fun y => gram g y (chartBasis x y) j k) x) / 2 := by
  have he (i : Fin M.dim) : extend x (basis x i) = coordField x i := rfl
  have hc : coordField x k x = basis x k :=
    (coord_eq x k x (mem_extChartAt_source x)).trans (center x k)
  simp only [koszul, he, hc, bracket_zero hM, map_zero, sub_zero, add_zero,
    metricDerivative hM]

theorem centeredConnection :
    Specs.IndexGeometry.GEO12.HeatCoordinateConnection.centeredConnection := by
  intro M E A μ x
  refine ⟨center x, coord_eq x, ?_⟩
  intro j k
  dsimp only
  have hb : chartBasis x x = basis x := DFunLike.ext _ _ (center x)
  unfold leviCivita sharp
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro l _
  rw [koszulCoordinates A.closed, hb]
  rfl

end IndexGeometry.GEO12.HeatCoordinateConnection
