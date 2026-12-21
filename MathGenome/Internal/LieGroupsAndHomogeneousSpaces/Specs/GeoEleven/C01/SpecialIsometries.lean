import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.IsometryMatrices
import Mathlib.Geometry.Manifold.Instances.Sphere

open Set Topology
open scoped Matrix
open scoped ContDiff Manifold Matrix.Norms.Operator Specs.GeoEleven.MatrixGL

namespace Specs.GeoEleven.SpecialIsometries

open _root_.GeoEleven
open MatrixModels IsometryMatrices

noncomputable section

attribute [local instance] LieRing.ofAssociativeRing

@[local instance]
private theorem lieGroupMinSmoothness
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G] :
    LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by simp)

local notation "Mat[" n "," K "]" => Matrix (Fin n) (Fin n) K

/-- Real skew-symmetric matrices with the matrix commutator. -/
def skewSymmetric (n : ℕ) : LieSubalgebra ℝ Mat[n, ℝ] where
  carrier := {x | xᵀ = -x}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change xᵀ = -x at hx
    change yᵀ = -y at hy
    change (x + y)ᵀ = -(x + y)
    rw [Matrix.transpose_add, hx, hy, neg_add]
  smul_mem' := by
    intro r x hx
    change xᵀ = -x at hx
    change (r • x)ᵀ = -(r • x)
    rw [Matrix.transpose_smul, hx, smul_neg]
  lie_mem' := by
    intro x y hx hy
    change xᵀ = -x at hx
    change yᵀ = -y at hy
    change (x * y - y * x)ᵀ = -(x * y - y * x)
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, hx, hy]
    simp

/-- Complex trace-zero skew-Hermitian matrices with the matrix commutator. -/
def traceZeroSkewHermitian (n : ℕ) : LieSubalgebra ℝ Mat[n, ℂ] where
  carrier := {x | star x = -x ∧ Matrix.trace x = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change star x = -x ∧ Matrix.trace x = 0 at hx
    change star y = -y ∧ Matrix.trace y = 0 at hy
    change star (x + y) = -(x + y) ∧ Matrix.trace (x + y) = 0
    rw [star_add, hx.1, hy.1, neg_add, Matrix.trace_add, hx.2, hy.2, add_zero]
    exact ⟨rfl, rfl⟩
  smul_mem' := by
    intro r x hx
    change star x = -x ∧ Matrix.trace x = 0 at hx
    change star (r • x) = -(r • x) ∧ Matrix.trace (r • x) = 0
    letI : StarModule ℝ Mat[n, ℂ] := realStarModule ℂ _
    rw [star_smul, show star r = r from rfl, hx.1, smul_neg, Matrix.trace_smul, hx.2, smul_zero]
    exact ⟨rfl, rfl⟩
  lie_mem' := by
    intro x y hx hy
    change star x = -x ∧ Matrix.trace x = 0 at hx
    change star y = -y ∧ Matrix.trace y = 0 at hy
    change star (x * y - y * x) = -(x * y - y * x) ∧ Matrix.trace (x * y - y * x) = 0
    rw [star_sub, star_mul, star_mul, hx.1, hy.1, Matrix.trace_sub, Matrix.trace_mul_comm x y]
    simp

set_option backward.isDefEq.respectTransparency false in
/-- The determinant-one orthogonal group with the open-subgroup geometry and
the tangent identification given by differentiating the matrix inclusion. -/
def specialOrthogonalGeometryType : Prop :=
  ∀ (n : ℕ), 1 ≤ n →
    let R := Mat[n, ℝ]
    letI : StarModule ℝ R := realStarModule ℝ R
    let A := IsometryModel R
    let j := specialIsometryToIsometryValue n ℝ
    (∀ a : OValue n, (subgroupMatrixValValue (OValue n) a).det = 1 ∨
      (subgroupMatrixValValue (OValue n) a).det = -1) ∧
    IsOpenEmbedding j ∧
    ∃ c : ChartedSpace A (OValue n), ∃ d : ChartedSpace A (SOValue n),
      IsSliceAtlas (E := R) (IsometryNormalModel R) (OValue n : Set (GLValue n ℝ)) c ∧
      (letI := c
       letI := d
       IsManifold 𝓘(ℝ, A) ∞ (OValue n) ∧
       ∃ _ : LieGroup 𝓘(ℝ, A) ∞ (OValue n),
       IsManifold 𝓘(ℝ, A) ∞ (SOValue n) ∧
       ∃ _ : LieGroup 𝓘(ℝ, A) ∞ (SOValue n),
         SmoothEmbedding 𝓘(ℝ, A) 𝓘(ℝ, A) j ∧
         (∀ a : SOValue n, Function.Surjective (mfderiv 𝓘(ℝ, A) 𝓘(ℝ, A) j a)) ∧
         SmoothEmbedding 𝓘(ℝ, A) 𝓘(ℝ, R) (subgroupMatrixValValue (SOValue n)) ∧
         ∃ e : GroupLieAlgebra 𝓘(ℝ, A) (SOValue n) ≃ₗ⁅ℝ⁆ skewSymmetric n,
           ∀ v, (e v : R) =
             mfderiv 𝓘(ℝ, A) 𝓘(ℝ, R) (subgroupMatrixValValue (SOValue n)) 1 v)

set_option backward.isDefEq.respectTransparency false in
/-- The complex determinant is a smooth submersion onto the unit circle.
Its identity fiber is an embedded real Lie group, with the tangent
identification given by differentiating the matrix inclusion. -/
def specialUnitaryGeometryType : Prop :=
  ∀ (n : ℕ), 1 ≤ n →
    let R := Mat[n, ℂ]
    letI : StarModule ℝ R := realStarModule ℂ R
    let A := IsometryModel R
    let B := EuclideanSpace ℝ (Fin (Module.finrank ℝ A - 1))
    let j := specialIsometryToIsometryValue n ℂ
    ∃ c : ChartedSpace A (UValue n), ∃ d : ChartedSpace B (SUValue n),
      IsSliceAtlas (E := R) (IsometryNormalModel R) (UValue n : Set (GLValue n ℂ)) c ∧
      (letI := c
       letI := d
       IsManifold 𝓘(ℝ, A) ∞ (UValue n) ∧
       ∃ _ : LieGroup 𝓘(ℝ, A) ∞ (UValue n),
       IsManifold 𝓘(ℝ, B) ∞ (SUValue n) ∧
       ∃ _ : LieGroup 𝓘(ℝ, B) ∞ (SUValue n),
       ∃ detU : UValue n →* Circle,
         (∀ a, (detU a : ℂ) = (subgroupMatrixValValue (UValue n) a).det) ∧
         ContMDiff 𝓘(ℝ, A) (𝓡 1) ∞ detU ∧ Function.Surjective detU ∧
         (∀ a : UValue n, Function.Surjective (mfderiv 𝓘(ℝ, A) (𝓡 1) detU a)) ∧
         Set.range j = detU ⁻¹' {1} ∧
         SmoothEmbedding 𝓘(ℝ, B) 𝓘(ℝ, A) j ∧
         SmoothEmbedding 𝓘(ℝ, B) 𝓘(ℝ, R) (subgroupMatrixValValue (SUValue n)) ∧
         ∃ e : GroupLieAlgebra 𝓘(ℝ, B) (SUValue n) ≃ₗ⁅ℝ⁆ traceZeroSkewHermitian n,
           ∀ v, (e v : R) =
             mfderiv 𝓘(ℝ, B) 𝓘(ℝ, R) (subgroupMatrixValValue (SUValue n)) 1 v)

end

end Specs.GeoEleven.SpecialIsometries
