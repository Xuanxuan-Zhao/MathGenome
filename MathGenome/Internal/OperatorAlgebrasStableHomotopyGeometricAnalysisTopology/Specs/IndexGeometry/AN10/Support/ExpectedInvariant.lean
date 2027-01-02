import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.D03.Tomita
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.Expectation
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

noncomputable section
namespace IndexGeometry.AN10.ExpectedInvariant.Spec
open Star.Spec Modular.Spec D03.Spec
universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : StarSubalgebra ℂ (Operator H)}

def orbit (N : StarSubalgebra ℂ M) (Ω : H) : N →ₗ[ℂ] H where
  toFun y := y.val.val Ω
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def space (N : StarSubalgebra ℂ M) (Ω : H) :=
  (LinearMap.range (orbit N Ω)).topologicalClosure

def projection (N : StarSubalgebra ℂ M) (Ω : H) : Operator H :=
  letI : CompleteSpace (space N Ω) :=
    (LinearMap.range (orbit N Ω)).isClosed_topologicalClosure.completeSpace_coe
  (space N Ω).starProjection

/-- Only the algebraic bimodule, range and preservation conditions are needed. -/
def preserves (N : StarSubalgebra ℂ M) (Ω : H) (E : M →ₗ[ℂ] M) : Prop :=
  (∀ x, E x ∈ N) ∧
  (∀ y ∈ N, ∀ x : M, E (y * x) = y * E x ∧ E (x * y) = E x * y) ∧
  ∀ x, phi H M Ω (E x) = phi H M Ω x

def expectedInvariant : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : StarSubalgebra ℂ (Operator H)) (Ω : H), Setting H M Ω →
    ∀ (N : StarSubalgebra ℂ M) (E : M →ₗ[ℂ] M), preserves N Ω E →
      (∀ x, (E x).val Ω = projection N Ω (x.val Ω)) ∧
      (∀ F, preserves N Ω F → F = E) ∧
      ∀ σ, modularGroup H M σ → implementsModular H M Ω σ →
        ∀ t, σ t '' (N : Set M) = (N : Set M)

end IndexGeometry.AN10.ExpectedInvariant.Spec
