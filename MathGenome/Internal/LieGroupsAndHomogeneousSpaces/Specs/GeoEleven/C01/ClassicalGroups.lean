import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.SpecialLinear
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.SpecialIsometries

open scoped ContDiff Manifold Matrix.Norms.Operator Specs.GeoEleven.MatrixGL
open Set Topology

namespace Specs.GeoEleven.ClassicalGroups

open _root_.GeoEleven MatrixModels MatrixGL IsometryMatrices SpecialIsometries

noncomputable section

attribute [local instance] LieRing.ofAssociativeRing

@[local instance]
private theorem lieGroupMinSmoothness
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G] :
    LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by simp)

local notation "Mat[" n "," K "]" => Matrix (Fin n) (Fin n) K

/-- The real Lie subalgebra of skew-Hermitian matrices. -/
def skewHermitian (n : ℕ) : LieSubalgebra ℝ Mat[n, ℂ] :=
  letI : StarModule ℝ Mat[n, ℂ] := realStarModule ℂ _
  { toSubmodule := skewAdjoint.submodule ℝ Mat[n, ℂ]
    lie_mem' := by
      intro x y hx hy
      change star x = -x at hx
      change star y = -y at hy
      change star (x * y - y * x) = -(x * y - y * x)
      rw [star_sub, star_mul, star_mul, hx, hy, neg_mul_neg, neg_mul_neg, neg_sub] }

abbrev SpecialLinearModel (n : ℕ) (K : Type*) [RCLike K] :=
  EuclideanSpace ℝ (Fin (Module.finrank ℝ Mat[n, K] - Module.finrank ℝ K))

/-- The chosen real chart structure and identification by the matrix inclusion at the identity. -/
def MatrixGroupGeometry {E G R L : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G]
    [NormedAddCommGroup R] [NormedSpace ℝ R] [LieRing L] [LieAlgebra ℝ L]
    (i : G → R) (val : L → R) : Prop :=
  T2Space G ∧ SecondCountableTopology G ∧ IsManifold 𝓘(ℝ, E) ∞ G ∧
    SmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, R) i ∧
    ∃ h : LieGroup 𝓘(ℝ, E) ∞ G,
      letI := h
      ∃ e : GroupLieAlgebra 𝓘(ℝ, E) G ≃ₗ⁅ℝ⁆ L,
        ∀ v, val (e v) = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, R) i 1 v

/-- A smooth group inclusion commutes with the ambient matrix maps and their identity
differentials. The latter are the maps implementing the tangent identifications. -/
def CompatibleInclusion {E F G H R : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Group G] [TopologicalSpace G] [ChartedSpace E G]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Group H] [TopologicalSpace H] [ChartedSpace F H]
    [NormedAddCommGroup R] [NormedSpace ℝ R] [Monoid R]
    (j : G →* H) (iG : G →* R) (iH : H →* R) : Prop :=
  ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ j ∧ iH.comp j = iG ∧
    ∀ v : TangentSpace 𝓘(ℝ, E) (1 : G),
      mfderiv 𝓘(ℝ, F) 𝓘(ℝ, R) iH 1 (LieGroups.groupHomDifferentialValue j v) =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, R) iG 1 v

set_option backward.isDefEq.respectTransparency false in
def generalLinearType : Prop :=
  ∀ (n : ℕ) (K : Type*) [RCLike K], 1 ≤ n →
    letI := matrixGLChartedSpace n K
    IsOpenEmbedding (matrixValValue n K) ∧
    Set.range (matrixValValue n K) = {A | A.det ≠ 0} ∧
    MatrixGroupGeometry (E := Mat[n, K]) (matrixValValue n K) (id : Mat[n, K] → Mat[n, K])

set_option backward.isDefEq.respectTransparency false in
def specialLinearType : Prop :=
  ∀ (n : ℕ) (K : Type*) [RCLike K], 1 ≤ n →
    letI := matrixGLChartedSpace n K
    let H := SLValue n K
    ∃ c : ChartedSpace (SpecialLinearModel n K) H,
      letI := c
      MatrixGroupGeometry (E := SpecialLinearModel n K) (subgroupMatrixValValue H)
          (Subtype.val : SpecialLinear.traceZeroValue n K → Mat[n, K]) ∧
      CompatibleInclusion (E := SpecialLinearModel n K) (F := Mat[n, K])
        H.subtype (subgroupMatrixValValue H) (matrixValValue n K)

set_option backward.isDefEq.respectTransparency false in
/-- Both special-to-ambient paths use the same charts and matrix coordinates. -/
def IsometryPairGeometry (n : ℕ) (K : Type*) [RCLike K]
    [StarModule ℝ Mat[n, K]] (B : Type*) [NormedAddCommGroup B] [NormedSpace ℝ B]
    [FiniteDimensional ℝ B] (L L₀ : LieSubalgebra ℝ Mat[n, K]) : Prop :=
  letI := matrixGLChartedSpace n K
  let H := isometrySubgroupValue n K
  let H₀ := specialIsometrySubgroupValue n K
  let S := SLValue n K
  ∃ c : ChartedSpace (IsometryModel Mat[n, K]) H,
    ∃ d : ChartedSpace B H₀,
      ∃ s : ChartedSpace (SpecialLinearModel n K) S,
        letI := c
        letI := d
        letI := s
        MatrixGroupGeometry (E := IsometryModel Mat[n, K]) (subgroupMatrixValValue H) (Subtype.val : L → Mat[n, K]) ∧
        MatrixGroupGeometry (E := B) (subgroupMatrixValValue H₀) (Subtype.val : L₀ → Mat[n, K]) ∧
        MatrixGroupGeometry (E := SpecialLinearModel n K) (subgroupMatrixValValue S)
          (Subtype.val : SpecialLinear.traceZeroValue n K → Mat[n, K]) ∧
        CompatibleInclusion (E := IsometryModel Mat[n, K]) (F := Mat[n, K]) H.subtype (subgroupMatrixValValue H) (matrixValValue n K) ∧
        CompatibleInclusion (E := SpecialLinearModel n K) (F := Mat[n, K]) S.subtype (subgroupMatrixValValue S) (matrixValValue n K) ∧
        CompatibleInclusion (E := B) (F := IsometryModel Mat[n, K]) (specialIsometryToIsometryValue n K)
          (subgroupMatrixValValue H₀) (subgroupMatrixValValue H) ∧
        CompatibleInclusion (E := B) (F := SpecialLinearModel n K) (specialIsometryToSLValue n K)
          (subgroupMatrixValValue H₀) (subgroupMatrixValValue S)

def orthogonalType : Prop :=
  ∀ (n : ℕ), 1 ≤ n →
    letI : StarModule ℝ Mat[n, ℝ] := realStarModule ℝ _
    IsometryPairGeometry n ℝ (IsometryModel Mat[n, ℝ]) (skewSymmetric n) (skewSymmetric n)

def unitaryType : Prop :=
  ∀ (n : ℕ), 1 ≤ n →
    letI : StarModule ℝ Mat[n, ℂ] := realStarModule ℂ _
    let B := EuclideanSpace ℝ (Fin (Module.finrank ℝ (IsometryModel Mat[n, ℂ]) - 1))
    IsometryPairGeometry n ℂ B (skewHermitian n) (traceZeroSkewHermitian n)

end

end Specs.GeoEleven.ClassicalGroups
