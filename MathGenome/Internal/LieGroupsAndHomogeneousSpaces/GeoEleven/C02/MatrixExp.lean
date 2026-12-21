import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.ClassicalGroups
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.ExpNaturality
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.LinearExp
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C02.MatrixExp

open scoped ContDiff Manifold Matrix.Norms.Operator Specs.GeoEleven.MatrixGL

namespace GeoEleven.MatrixExp

open Specs.GeoEleven.MatrixExp Specs.GeoEleven.ClassicalGroups
open Specs.GeoEleven.MatrixModels Specs.GeoEleven.MatrixGL
open Specs.GeoEleven.IsometryMatrices Specs.GeoEleven.SpecialIsometries

local notation "Mat[" n "," K "]" => Matrix (Fin n) (Fin n) K

noncomputable section

attribute [local instance] LieRing.ofAssociativeRing

theorem generalLinearExp.{u} : generalLinearExpType.{u} := LinearExp.matrixExp

private theorem MatrixGroupExp.ofInclusion
    {E F G H R L M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [Group H] [TopologicalSpace H] [ChartedSpace F H]
    [NormedRing R] [NormedAlgebra ℝ R] [LieRing L] [LieAlgebra ℝ L]
    [LieRing M] [LieAlgebra ℝ M]
    {j : G →* H} {iG : G →* R} {iH : H →* R} {valG : L → R} {valH : M → R}
    (hG : MatrixGroupGeometry (E := E) iG valG)
    (hH : MatrixGroupExp (E := F) iH valH)
    (hj : CompatibleInclusion (E := E) (F := F) j iG iH) :
    MatrixGroupExp (E := E) iG valG := by
  refine ⟨hG, ?_⟩
  obtain ⟨tG, sG, mG, _, ⟨lG, _⟩⟩ := hG
  obtain ⟨⟨tH, sH, mH, _, ⟨lH, _⟩⟩, hSeries⟩ := hH
  let : T2Space G := tG
  let : SecondCountableTopology G := sG
  let : IsManifold 𝓘(ℝ, E) ∞ G := mG
  let : LieGroup 𝓘(ℝ, E) ∞ G := lG
  let : T2Space H := tH
  let : SecondCountableTopology H := sH
  let : IsManifold 𝓘(ℝ, F) ∞ H := mH
  let : LieGroup 𝓘(ℝ, F) ∞ H := lH
  obtain ⟨hSmooth, hComp, hDiff⟩ := hj
  intro X
  let D := Specs.GeoEleven.LieGroups.groupHomDifferentialValue (E := E) (F := F) j
  have hNat : j (Specs.GeoEleven.Exponential.expValue X) =
      Specs.GeoEleven.Exponential.expValue (D X) :=
    Exponential.map_exp j hSmooth X
  have hImage : iH (Specs.GeoEleven.Exponential.expValue (D X)) =
      iG (Specs.GeoEleven.Exponential.expValue X) :=
    (congrArg iH hNat.symm).trans (DFunLike.congr_fun hComp _)
  have hInput : mfderiv 𝓘(ℝ, F) 𝓘(ℝ, R) iH 1 (D X) =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, R) iG 1 X := hDiff X
  simpa only [hImage, hInput] using hSeries (D X)

set_option backward.isDefEq.respectTransparency false in
private theorem generalLinearGroupExp (n : ℕ) (K : Type*) [RCLike K] (hn : 1 ≤ n) :
    let := matrixGLChartedSpace n K
    MatrixGroupExp (E := Mat[n, K]) (matrixValValue n K) (id : Mat[n, K] → Mat[n, K]) :=
  ⟨(generalLinearMatrixGroups n K hn).2.2, generalLinearExp n K⟩

set_option backward.isDefEq.respectTransparency false in
theorem specialLinearExp : specialLinearExpType := by
  intro n K _ hn
  let := matrixGLChartedSpace n K
  obtain ⟨c, hGeometry, hInclusion⟩ := specialLinearMatrixGroups n K hn
  let := c
  exact ⟨c, MatrixGroupExp.ofInclusion hGeometry (generalLinearGroupExp n K hn) hInclusion⟩

set_option backward.isDefEq.respectTransparency false in
private theorem isometryPairExp_of_geometry
    (n : ℕ) (K : Type*) [RCLike K] [StarModule ℝ Mat[n, K]] (hn : 1 ≤ n)
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    {L L₀ : LieSubalgebra ℝ Mat[n, K]} (h : IsometryPairGeometry n K B L L₀) :
    IsometryPairExp n K B L L₀ := by
  let := matrixGLChartedSpace n K
  obtain ⟨c, d, _, hGeometry, hSpecial, _, hInclusion, _, hSpecialInclusion, _⟩ := h
  let := c
  let := d
  have hExp := MatrixGroupExp.ofInclusion hGeometry (generalLinearGroupExp n K hn) hInclusion
  exact ⟨c, d, hExp, MatrixGroupExp.ofInclusion hSpecial hExp hSpecialInclusion⟩

theorem orthogonalExp : orthogonalExpType := by
  intro n hn
  let : StarModule ℝ Mat[n, ℝ] := realStarModule ℝ _
  exact isometryPairExp_of_geometry n ℝ hn (orthogonalMatrixGroups n hn)

theorem unitaryExp : unitaryExpType := by
  intro n hn
  let : StarModule ℝ Mat[n, ℂ] := realStarModule ℂ _
  exact isometryPairExp_of_geometry n ℂ hn (unitaryMatrixGroups n hn)

end

end GeoEleven.MatrixExp
