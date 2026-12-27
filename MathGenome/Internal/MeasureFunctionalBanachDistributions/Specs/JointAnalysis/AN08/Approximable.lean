import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! AN08-C06-03. These definitions work before imposing completeness on X and Y. -/
namespace JointAnalysis.AN08.Specs

variable (𝕜 X Y : Type*) [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

def operatorSubmoduleType :=
  ∀ (𝕜 X Y : Type*) [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y], Submodule 𝕜 (X →L[𝕜] Y)

/-- Bounded linear operators with finite-dimensional range. -/
def finiteRank : Submodule 𝕜 (X →L[𝕜] Y) where
  carrier := {T | FiniteDimensional 𝕜 (LinearMap.range T.toLinearMap)}
  zero_mem' := by
    change FiniteDimensional 𝕜 (LinearMap.range (0 : X →ₗ[𝕜] Y))
    rw [LinearMap.range_zero]
    infer_instance
  add_mem' := by
    intro S T hS hT
    change FiniteDimensional 𝕜 (LinearMap.range S.toLinearMap) at hS
    change FiniteDimensional 𝕜 (LinearMap.range T.toLinearMap) at hT
    exact Submodule.finiteDimensional_of_le (LinearMap.range_add_le S.toLinearMap T.toLinearMap)
  smul_mem' := by
    intro c T hT
    change FiniteDimensional 𝕜 (LinearMap.range T.toLinearMap) at hT
    exact Submodule.finiteDimensional_of_le (LinearMap.range_smul_le_range T.toLinearMap c)

/-- The approximable operators, with closure in the operator norm. -/
def approximable : Submodule 𝕜 (X →L[𝕜] Y) :=
  (finiteRank 𝕜 X Y).topologicalClosure

end JointAnalysis.AN08.Specs
