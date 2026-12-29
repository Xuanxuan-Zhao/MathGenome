import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.Instances.Real.Lemmas

noncomputable section
namespace JointExpansions.AN13

variable {K : Type*} [TopologicalSpace K] (V : Submodule ℝ C(K, ℝ))

def pointEval (x : K) : V →ₗ[ℝ] ℝ where
  toFun v := v.val x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def nodeEval {d : ℕ} (x : Fin d → K) : V →ₗ[ℝ] (Fin d → ℝ) :=
  LinearMap.pi (fun i => pointEval V (x i))

def IsHaar (d : ℕ) : Prop :=
  ∀ x : Fin d → K, Function.Injective x → Function.Bijective (nodeEval V x)

namespace Expected

def haarType := ∀ {K : Type*} [TopologicalSpace K], Submodule ℝ C(K, ℝ) → ℕ → Prop

def zeroBound : Prop :=
  ∀ {K : Type*} [TopologicalSpace K] (V : Submodule ℝ C(K, ℝ))
    [FiniteDimensional ℝ V] {d : ℕ}, 1 ≤ d → ↑d ≤ (Set.univ : Set K).encard →
    Module.finrank ℝ V = d →
    (IsHaar V d ↔ ∀ v : V, v ≠ 0 → {x : K | v.val x = 0}.encard < ↑d)

def independence : Prop :=
  ∀ {K : Type*} [TopologicalSpace K] (V : Submodule ℝ C(K, ℝ))
    {d : ℕ}, ↑d ≤ (Set.univ : Set K).encard → IsHaar V d →
    ∀ {s : ℕ}, s ≤ d → ∀ x : Fin s → K, Function.Injective x →
      LinearIndependent ℝ (fun i => pointEval V (x i))

end Expected
end JointExpansions.AN13
