import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C02.ExponentialCoordinates
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.ExpLocal
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.ExpNaturality
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.MatrixExp

open scoped ContDiff Manifold Matrix.Norms.Operator Specs.GeoEleven.MatrixGL

namespace GeoEleven.ExponentialCoordinates

open Specs.GeoEleven.ExponentialCoordinates Specs.GeoEleven.MatrixExp
open Specs.GeoEleven.MatrixModels Specs.GeoEleven.MatrixGL
open Specs.GeoEleven.ClassicalGroups Specs.GeoEleven.IsometryMatrices

attribute [local instance] LieRing.ofAssociativeRing

theorem localExponential : localExponentialType := by
  intro E G _ _ _ _ _ _ _ _ _ _
  obtain ⟨d, hSource, hTarget, hAgreement, hLeft, hRight, _⟩ :=
    ExpLocal.exists_localLog (E := E) (G := G)
  exact ⟨Exponential.contMDiff_exp, Exponential.exp_zero, ExpLocal.mfderiv_exp_zero,
    d, hSource, hTarget, hAgreement, hLeft, hRight⟩

set_option linter.overlappingInstances false in
theorem naturality : naturalityType := Exponential.map_exp

private theorem matrixSeriesInCoordinates
    {E G R L : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G]
    [NormedRing R] [NormedAlgebra ℝ R] [LieRing L] [LieAlgebra ℝ L]
    {i : G →* R} {val : L → R} (h : MatrixGroupExp (E := E) i val) :
    MatrixSeriesInCoordinates (E := E) i val := by
  obtain ⟨⟨hT2, hCountable, hManifold, hEmbedding, hLie, e, he⟩, hSeries⟩ := h
  refine ⟨hT2, hCountable, hManifold, hEmbedding, hLie, e, he, fun X => ?_⟩
  have hInput := he (e.symm X)
  rw [e.apply_symm_apply] at hInput
  simpa only [← hInput] using hSeries (e.symm X)

set_option backward.isDefEq.respectTransparency false in
theorem generalLinearSeries : generalLinearSeriesType := by
  intro n K _ hn
  let := matrixGLChartedSpace n K
  exact matrixSeriesInCoordinates
    ⟨(generalLinearMatrixGroups n K hn).2.2, MatrixExp.generalLinearExp n K⟩

set_option backward.isDefEq.respectTransparency false in
theorem specialLinearSeries : specialLinearSeriesType := by
  intro n K _ hn
  obtain ⟨c, h⟩ := MatrixExp.specialLinearExp n K hn
  let := c
  exact ⟨c, matrixSeriesInCoordinates h⟩

set_option backward.isDefEq.respectTransparency false in
theorem orthogonalSeries : orthogonalSeriesType := by
  intro n hn
  let : StarModule ℝ (Matrix (Fin n) (Fin n) ℝ) := realStarModule ℝ _
  obtain ⟨c, d, h, hSpecial⟩ := MatrixExp.orthogonalExp n hn
  let := c
  let := d
  exact ⟨c, d, matrixSeriesInCoordinates h, matrixSeriesInCoordinates hSpecial⟩

set_option backward.isDefEq.respectTransparency false in
theorem unitarySeries : unitarySeriesType := by
  intro n hn
  let : StarModule ℝ (Matrix (Fin n) (Fin n) ℂ) := realStarModule ℂ _
  obtain ⟨c, d, h, hSpecial⟩ := MatrixExp.unitaryExp n hn
  let := c
  let := d
  exact ⟨c, d, matrixSeriesInCoordinates h, matrixSeriesInCoordinates hSpecial⟩

end GeoEleven.ExponentialCoordinates
