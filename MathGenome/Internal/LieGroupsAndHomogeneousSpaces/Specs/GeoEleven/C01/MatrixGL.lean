import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.MatrixModels
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.TangentLie

open scoped ContDiff Manifold Matrix.Norms.Operator
open Set Topology

noncomputable section

namespace Specs.GeoEleven.MatrixGL

attribute [local instance] LieRing.ofAssociativeRing

/-- The identification uses the ambient derivative, and the Lie equivalence uses
the commutator Lie algebra of the real associative algebra. -/
def UnitsGeometry (R : Type*) [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R] : Prop :=
  IsOpenEmbedding (Units.val : Rˣ → R) ∧
  ContMDiff 𝓘(ℝ, R) 𝓘(ℝ, R) ∞ (Units.val : Rˣ → R) ∧
  (∀ a : Rˣ, (mfderiv 𝓘(ℝ, R) 𝓘(ℝ, R) (Units.val : Rˣ → R) a).IsInvertible) ∧
  (∀ (v : GroupLieAlgebra 𝓘(ℝ, R) Rˣ) (a : Rˣ),
    mfderiv 𝓘(ℝ, R) 𝓘(ℝ, R) (Units.val : Rˣ → R) a (mulInvariantVectorField v a) =
      (a : R) * (show R from mfderiv 𝓘(ℝ, R) 𝓘(ℝ, R) (Units.val : Rˣ → R) 1 v)) ∧
  ∃ e : GroupLieAlgebra 𝓘(ℝ, R) Rˣ ≃ₗ⁅ℝ⁆ R,
    ∀ v, e v = mfderiv 𝓘(ℝ, R) 𝓘(ℝ, R) (Units.val : Rˣ → R) 1 v

def unitsGeometryType : Prop :=
  ∀ (R : Type*) [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    [FiniteDimensional ℝ R], UnitsGeometry R

scoped instance matrixComplete (n : ℕ) (𝕜 : Type*) [RCLike 𝕜] :
    CompleteSpace (Matrix (Fin n) (Fin n) 𝕜) :=
  FiniteDimensional.complete 𝕜 _

scoped instance matrixGLChartedSpace (n : ℕ) (𝕜 : Type*) [RCLike 𝕜] :
    ChartedSpace (Matrix (Fin n) (Fin n) 𝕜) (MatrixModels.GLValue n 𝕜) :=
  Units.instChartedSpace

set_option backward.isDefEq.respectTransparency false in
def matrixGLGeometryType : Prop :=
  ∀ (n : ℕ) (𝕜 : Type*) [RCLike 𝕜],
    letI := matrixGLChartedSpace n 𝕜
    UnitsGeometry (Matrix (Fin n) (Fin n) 𝕜) ∧
    Set.range (MatrixModels.matrixValValue n 𝕜) = {A | A.det ≠ 0} ∧
    Nonempty (LieGroup 𝓘(ℝ, Matrix (Fin n) (Fin n) 𝕜) ∞ (MatrixModels.GLValue n 𝕜)) ∧
    FiniteDimensional ℝ (Matrix (Fin n) (Fin n) 𝕜) ∧
    T2Space (MatrixModels.GLValue n 𝕜) ∧ SecondCountableTopology (MatrixModels.GLValue n 𝕜)

section Endomorphisms

variable {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  [FiniteDimensional 𝕜 V]

/-- Algebraic and continuous endomorphisms agree in finite dimension. -/
noncomputable def endToContinuousValue : (V →ₗ[𝕜] V) ≃ₐ[𝕜] (V →L[𝕜] V) :=
  { LinearMap.toContinuousLinearMap with
    map_mul' := fun _ _ => rfl
    commutes' := fun _ => rfl }

def endToContinuousType.{u, v} :=
  ∀ {𝕜 : Type u} {V : Type v} [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    [FiniteDimensional 𝕜 V], (V →ₗ[𝕜] V) ≃ₐ[𝕜] (V →L[𝕜] V)

def matrixGLToEndType.{u, v} :=
  ∀ {n : ℕ} {𝕜 : Type u} {V : Type v} [RCLike 𝕜] [NormedAddCommGroup V]
    [NormedSpace 𝕜 V] [FiniteDimensional 𝕜 V],
    Module.Basis (Fin n) 𝕜 V → (MatrixModels.GLValue n 𝕜 ≃* (V →L[𝕜] V)ˣ)

noncomputable def matrixGLToEndValue : matrixGLToEndType := by
  intro n 𝕜 V _ _ _ _ b
  exact Units.mapEquiv ((Matrix.toLinAlgEquiv b).trans endToContinuousValue).toMulEquiv

scoped instance endComplete (𝕜 V : Type*) [RCLike 𝕜] [NormedAddCommGroup V]
    [NormedSpace 𝕜 V] [FiniteDimensional 𝕜 V] : CompleteSpace (V →L[𝕜] V) := by
  letI : CompleteSpace V := FiniteDimensional.complete 𝕜 V
  infer_instance

scoped instance endRealAlgebra (𝕜 V : Type*) [RCLike 𝕜]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] : NormedAlgebra ℝ (V →L[𝕜] V) :=
  NormedAlgebra.restrictScalars ℝ 𝕜 _

def endGLGeometryType : Prop :=
  ∀ (𝕜 V : Type*) [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    [FiniteDimensional 𝕜 V],
    UnitsGeometry (V →L[𝕜] V) ∧
    Nonempty (LieGroup 𝓘(ℝ, V →L[𝕜] V) ∞ (V →L[𝕜] V)ˣ) ∧
    FiniteDimensional ℝ (V →L[𝕜] V) ∧
    T2Space (V →L[𝕜] V)ˣ ∧ SecondCountableTopology (V →L[𝕜] V)ˣ

set_option backward.isDefEq.respectTransparency false in
def matrixGLToEnd_smoothType : Prop :=
  ∀ {n : ℕ} {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    [FiniteDimensional 𝕜 V] (b : Module.Basis (Fin n) 𝕜 V),
    letI := matrixGLChartedSpace n 𝕜
    ContMDiff 𝓘(ℝ, Matrix (Fin n) (Fin n) 𝕜) 𝓘(ℝ, V →L[𝕜] V) ∞ (matrixGLToEndValue b) ∧
    ContMDiff 𝓘(ℝ, V →L[𝕜] V) 𝓘(ℝ, Matrix (Fin n) (Fin n) 𝕜) ∞
      (matrixGLToEndValue b).symm

def contMDiff_endGL_iffType : Prop :=
  ∀ {𝕜 V E M : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    [FiniteDimensional 𝕜 V] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] (f : M → (V →L[𝕜] V)ˣ),
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V →L[𝕜] V) ∞ f ↔
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V →L[𝕜] V) ∞ ((Units.val : (V →L[𝕜] V)ˣ → _) ∘ f)

def endGL_subsingletonType : Prop :=
  ∀ (𝕜 V : Type*) [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V] [Subsingleton V],
    Subsingleton (V →L[𝕜] V)ˣ

end Endomorphisms

/-- A basis supplies a coordinate norm even when the vector space is given algebraically. -/
noncomputable def basisNormValue {n : ℕ} {𝕜 V : Type*} [RCLike 𝕜]
    [AddCommGroup V] [Module 𝕜 V] (b : Module.Basis (Fin n) 𝕜 V) : NormedAddCommGroup V :=
  NormedAddCommGroup.induced V (Fin n → 𝕜) b.equivFun b.equivFun.injective

def basisNormType.{u, v} :=
  ∀ {n : ℕ} {𝕜 : Type u} {V : Type v} [RCLike 𝕜]
    [AddCommGroup V] [Module 𝕜 V], Module.Basis (Fin n) 𝕜 V → NormedAddCommGroup V

noncomputable def basisNormedSpaceValue {n : ℕ} {𝕜 V : Type*} [RCLike 𝕜]
    [AddCommGroup V] [Module 𝕜 V] (b : Module.Basis (Fin n) 𝕜 V) :
    letI := basisNormValue b
    NormedSpace 𝕜 V :=
  NormedSpace.induced 𝕜 V (Fin n → 𝕜) b.equivFun.toLinearMap

def basisNormedSpaceType.{u, v} :=
  ∀ {n : ℕ} {𝕜 : Type u} {V : Type v} [RCLike 𝕜]
    [AddCommGroup V] [Module 𝕜 V] (b : Module.Basis (Fin n) 𝕜 V),
    letI := basisNormValue b
    NormedSpace 𝕜 V

end Specs.GeoEleven.MatrixGL
