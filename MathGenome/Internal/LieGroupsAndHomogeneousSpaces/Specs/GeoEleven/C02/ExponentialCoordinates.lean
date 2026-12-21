import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C02.ExpLocal
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C02.ExpNaturality
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C02.MatrixExp

open Set
open scoped ContDiff Manifold Matrix.Norms.Operator Specs.GeoEleven.MatrixGL

namespace Specs.GeoEleven.ExponentialCoordinates

open _root_.GeoEleven
open MatrixModels MatrixGL ClassicalGroups IsometryMatrices SpecialIsometries

attribute [local instance] LieRing.ofAssociativeRing

@[local instance]
private theorem lieGroupMinSmoothness
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G] :
    LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by simp)

local notation "Mat[" n "," K "]" => Matrix (Fin n) (Fin n) K

/-- Exponential coordinates at the identity, with the local logarithm given
by the inverse of the partial diffeomorphism. -/
def localExponentialType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ChartedSpace E G]
    [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G],
    let expG : E → G := fun X => Exponential.expValue X
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ expG ∧ expG 0 = 1 ∧
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) expG 0 = ContinuousLinearMap.id ℝ E ∧
      ∃ d : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E G ∞,
        0 ∈ d.source ∧ (1 : G) ∈ d.target ∧ EqOn expG d d.source ∧
        LeftInvOn d.symm expG d.source ∧ RightInvOn d.symm expG d.target

/-- The naturality identity uses the differential of the homomorphism at one. -/
def naturalityType.{u, v, w, z} : Prop := ExpNaturality.map_expType.{u, v, w, z}

/-- The factorial series in the specified matrix Lie algebra. The equivalence
is induced by differentiating the matrix inclusion at the identity. -/
def MatrixSeriesInCoordinates {E G R L : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G]
    [NormedRing R] [NormedAlgebra ℝ R] [LieRing L] [LieAlgebra ℝ L]
    (i : G →* R) (val : L → R) : Prop :=
  T2Space G ∧ SecondCountableTopology G ∧ IsManifold 𝓘(ℝ, E) ∞ G ∧
    SmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, R) i ∧
    ∃ h : LieGroup 𝓘(ℝ, E) ∞ G,
      letI := h
      ∃ e : GroupLieAlgebra 𝓘(ℝ, E) G ≃ₗ⁅ℝ⁆ L,
        (∀ v, val (e v) = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, R) i 1 v) ∧
        ∀ X : L,
          let Y := i (Exponential.expValue (E := E) (e.symm X))
          Y = NormedSpace.exp (val X) ∧ LinearExp.ExpSeries (val X) Y

set_option backward.isDefEq.respectTransparency false in
def generalLinearSeriesType : Prop :=
  ∀ (n : ℕ) (K : Type*) [RCLike K], 1 ≤ n →
    letI := matrixGLChartedSpace n K
    MatrixSeriesInCoordinates (E := Mat[n, K]) (matrixValValue n K) (id : Mat[n, K] → Mat[n, K])

set_option backward.isDefEq.respectTransparency false in
def specialLinearSeriesType : Prop :=
  ∀ (n : ℕ) (K : Type*) [RCLike K], 1 ≤ n →
    let H := SLValue n K
    ∃ c : ChartedSpace (SpecialLinearModel n K) H,
      letI := c
      MatrixSeriesInCoordinates (E := SpecialLinearModel n K) (subgroupMatrixValValue H)
        (Subtype.val : SpecialLinear.traceZeroValue n K → Mat[n, K])

set_option backward.isDefEq.respectTransparency false in
def IsometrySeriesPair (n : ℕ) (K : Type*) [RCLike K] [StarModule ℝ Mat[n, K]]
    (B : Type*) [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    (L L₀ : LieSubalgebra ℝ Mat[n, K]) : Prop :=
  let H := isometrySubgroupValue n K
  let H₀ := specialIsometrySubgroupValue n K
  ∃ c : ChartedSpace (IsometryModel Mat[n, K]) H,
    ∃ d : ChartedSpace B H₀,
      letI := c
      letI := d
      MatrixSeriesInCoordinates (E := IsometryModel Mat[n, K]) (subgroupMatrixValValue H)
        (Subtype.val : L → Mat[n, K]) ∧
      MatrixSeriesInCoordinates (E := B) (subgroupMatrixValValue H₀)
        (Subtype.val : L₀ → Mat[n, K])

def orthogonalSeriesType : Prop :=
  ∀ (n : ℕ), 1 ≤ n →
    letI : StarModule ℝ Mat[n, ℝ] := realStarModule ℝ _
    IsometrySeriesPair n ℝ (IsometryModel Mat[n, ℝ]) (skewSymmetric n) (skewSymmetric n)

def unitarySeriesType : Prop :=
  ∀ (n : ℕ), 1 ≤ n →
    letI : StarModule ℝ Mat[n, ℂ] := realStarModule ℂ _
    let B := EuclideanSpace ℝ (Fin (Module.finrank ℝ (IsometryModel Mat[n, ℂ]) - 1))
    IsometrySeriesPair n ℂ B (skewHermitian n) (traceZeroSkewHermitian n)

end Specs.GeoEleven.ExponentialCoordinates
