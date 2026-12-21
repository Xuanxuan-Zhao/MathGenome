import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.MatrixGL
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.EmbeddedLie
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.RegularFiber

open scoped ContDiff Manifold Matrix.Norms.Operator Specs.GeoEleven.MatrixGL

namespace Specs.GeoEleven.SpecialLinear

open _root_.GeoEleven MatrixModels Specs.GeoEleven.MatrixGL

attribute [local instance] LieRing.ofAssociativeRing

@[local instance]
private theorem lieGroup_minSmoothness
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G] :
    LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by simp)

local notation "Mat[" n "," K "]" => Matrix (Fin n) (Fin n) K

/-- The determinant restricted to the open group of invertible matrices. -/
abbrev detOnGL (n : ℕ) (𝕜 : Type*) [RCLike 𝕜] (A : GLValue n 𝕜) : 𝕜 :=
  Matrix.det (matrixValValue n 𝕜 A)

/-- Trace-zero matrices with the bracket inherited from the associative matrix algebra. -/
def traceZeroValue (n : ℕ) (𝕜 : Type*) [RCLike 𝕜] : LieSubalgebra ℝ (Mat[n, 𝕜]) where
  toSubmodule := (Matrix.traceLinearMap (α := ℝ) (R := 𝕜) (n := Fin n)).ker
  lie_mem' := by
    intro X Y _ _
    change Matrix.trace (X * Y - Y * X) = 0
    rw [Matrix.trace_sub, Matrix.trace_mul_comm X Y, sub_self]

def traceZeroType.{u} :=
  ∀ (n : ℕ) (𝕜 : Type u) [RCLike 𝕜], LieSubalgebra ℝ (Mat[n, 𝕜])

def det_contDiffType : Prop :=
  ∀ (n : ℕ) (𝕜 : Type*) [RCLike 𝕜], ContDiff ℝ ∞ (Matrix.det : Mat[n, 𝕜] → 𝕜)

def det_fderivType : Prop :=
  ∀ (n : ℕ) (𝕜 : Type*) [RCLike 𝕜] (A : GLValue n 𝕜) (U : Mat[n, 𝕜]),
    fderiv ℝ Matrix.det (A : Mat[n, 𝕜]) U =
      detOnGL n 𝕜 A * Matrix.trace ((↑(A⁻¹) : Mat[n, 𝕜]) * U)

set_option backward.isDefEq.respectTransparency false in
def detOnGL_submersionType : Prop :=
  ∀ (n : ℕ) (𝕜 : Type*) [RCLike 𝕜], 1 ≤ n →
    letI := matrixGLChartedSpace n 𝕜
    ContMDiff 𝓘(ℝ, Mat[n, 𝕜]) 𝓘(ℝ, 𝕜) ∞ (detOnGL n 𝕜) ∧
      ∀ A : GLValue n 𝕜,
        let D := mfderiv 𝓘(ℝ, Mat[n, 𝕜]) 𝓘(ℝ, 𝕜) (detOnGL n 𝕜) A
        (∀ U : Mat[n, 𝕜], D U = detOnGL n 𝕜 A * Matrix.trace ((↑(A⁻¹) : Mat[n, 𝕜]) * U)) ∧
          Function.Surjective D

set_option backward.isDefEq.respectTransparency false in
/-- The charted structure is on the canonical determinant-one subgroup with its subtype
topology. The Lie equivalence is induced by differentiation of the matrix inclusion. -/
def specialLinearGeometryType : Prop :=
  ∀ (n : ℕ) (𝕜 : Type*) [RCLike 𝕜], 1 ≤ n →
    letI := matrixGLChartedSpace n 𝕜
    let H := SLValue n 𝕜
    let A := EuclideanSpace ℝ (Fin (Module.finrank ℝ Mat[n, 𝕜] - Module.finrank ℝ 𝕜))
    let B := EuclideanSpace ℝ (Fin (Module.finrank ℝ 𝕜))
    ∃ c : ChartedSpace A H,
      IsSliceAtlas (E := Mat[n, 𝕜]) B (H : Set (GLValue n 𝕜)) c ∧
      (letI := c
       ∃ _ : IsManifold 𝓘(ℝ, A) ∞ H, ∃ _ : LieGroup 𝓘(ℝ, A) ∞ H,
         SmoothEmbedding 𝓘(ℝ, A) 𝓘(ℝ, Mat[n, 𝕜]) (H.subtype : H → GLValue n 𝕜) ∧
         SmoothEmbedding 𝓘(ℝ, A) 𝓘(ℝ, Mat[n, 𝕜]) (subgroupMatrixValValue H) ∧
         ∃ e : GroupLieAlgebra 𝓘(ℝ, A) H ≃ₗ⁅ℝ⁆ traceZeroValue n 𝕜,
           ∀ v, (e v : Mat[n, 𝕜]) = mfderiv 𝓘(ℝ, A) 𝓘(ℝ, Mat[n, 𝕜]) (subgroupMatrixValValue H) 1 v)

end Specs.GeoEleven.SpecialLinear
