import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.ClassicalGroups
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C02.LinearExp

open scoped ContDiff Manifold Matrix.Norms.Operator Specs.GeoEleven.MatrixGL

namespace Specs.GeoEleven.MatrixExp

open ClassicalGroups MatrixModels MatrixGL IsometryMatrices SpecialIsometries

attribute [local instance] LieRing.ofAssociativeRing

local notation "Mat[" n "," K "]" => Matrix (Fin n) (Fin n) K

/-- The series has input the matrix of the tangent vector under the identity
differential of the inclusion. Its sum is the matrix of the Lie exponential. -/
def MatrixExponential {E G R : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G]
    [NormedRing R] [NormedAlgebra ℝ R] (i : G →* R) : Prop :=
  ∀ X : TangentSpace 𝓘(ℝ, E) (1 : G),
    let A : R := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, R) i 1 X
    let Y := i (Exponential.expValue (E := E) X)
    Y = NormedSpace.exp A ∧ LinearExp.ExpSeries A Y

/-- The full matrix group formula also holds in size zero. -/
abbrev generalLinearExpType.{u} : Prop := LinearExp.matrixExpType.{u}

/-- The atlas and tangent identification are the ones induced by the matrix embedding. -/
def MatrixGroupExp {E G R L : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G]
    [NormedRing R] [NormedAlgebra ℝ R] [LieRing L] [LieAlgebra ℝ L]
    (i : G →* R) (val : L → R) : Prop :=
  MatrixGroupGeometry (E := E) i val ∧ MatrixExponential (E := E) i

set_option backward.isDefEq.respectTransparency false in
def specialLinearExpType : Prop :=
  ∀ (n : ℕ) (K : Type*) [RCLike K], 1 ≤ n →
    let H := SLValue n K
    ∃ c : ChartedSpace (SpecialLinearModel n K) H,
      letI := c
      MatrixGroupExp (E := SpecialLinearModel n K) (subgroupMatrixValValue H)
        (Subtype.val : SpecialLinear.traceZeroValue n K → Mat[n, K])

set_option backward.isDefEq.respectTransparency false in
def IsometryPairExp (n : ℕ) (K : Type*) [RCLike K] [StarModule ℝ Mat[n, K]]
    (B : Type*) [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    (L L₀ : LieSubalgebra ℝ Mat[n, K]) : Prop :=
  let H := isometrySubgroupValue n K
  let H₀ := specialIsometrySubgroupValue n K
  ∃ c : ChartedSpace (IsometryModel Mat[n, K]) H,
    ∃ d : ChartedSpace B H₀,
      letI := c
      letI := d
      MatrixGroupExp (E := IsometryModel Mat[n, K]) (subgroupMatrixValValue H)
        (Subtype.val : L → Mat[n, K]) ∧
      MatrixGroupExp (E := B) (subgroupMatrixValValue H₀) (Subtype.val : L₀ → Mat[n, K])

def orthogonalExpType : Prop :=
  ∀ (n : ℕ), 1 ≤ n →
    letI : StarModule ℝ Mat[n, ℝ] := realStarModule ℝ _
    IsometryPairExp n ℝ (IsometryModel Mat[n, ℝ]) (skewSymmetric n) (skewSymmetric n)

def unitaryExpType : Prop :=
  ∀ (n : ℕ), 1 ≤ n →
    letI : StarModule ℝ Mat[n, ℂ] := realStarModule ℂ _
    let B := EuclideanSpace ℝ (Fin (Module.finrank ℝ (IsometryModel Mat[n, ℂ]) - 1))
    IsometryPairExp n ℂ B (skewHermitian n) (traceZeroSkewHermitian n)

end Specs.GeoEleven.MatrixExp
