import Mathlib.Analysis.RCLike.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

noncomputable section
namespace JointExpansions.AN13
open Polynomial
variable (𝕂 : Type*) [RCLike 𝕂] (a b : ℝ)

/-- Restriction to a real interval with the argument embedded into 𝕂. -/
def intervalRestrict : 𝕂[X] →ₗ[𝕂] C(Set.Icc a b, 𝕂) where
  toFun p := ⟨fun x => p.eval (x.val : 𝕂),
    p.continuous.comp (RCLike.continuous_ofReal.comp continuous_subtype_val)⟩
  map_add' p q := by ext x; simp
  map_smul' c p := by ext x; simp

/-- The bottom index represents the convention for degree −1. -/
def intervalPoly (n : WithBot ℕ) : Submodule 𝕂 C(Set.Icc a b, 𝕂) :=
  (degreeLE 𝕂 n).map (intervalRestrict 𝕂 a b)

namespace Expected

def restrictInjective : Prop :=
  ∀ (𝕂 : Type*) [RCLike 𝕂] (a b : ℝ),
  a < b → Function.Injective (intervalRestrict 𝕂 a b)

def polyBot : Prop :=
  ∀ (𝕂 : Type*) [RCLike 𝕂] (a b : ℝ),
  intervalPoly 𝕂 a b ⊥ = ⊥

def polyFinrank : Prop :=
  ∀ (𝕂 : Type*) [RCLike 𝕂] (a b : ℝ),
  a < b → ∀ n : ℕ, Module.finrank 𝕂 (intervalPoly 𝕂 a b n) = n + 1

def polySpan : Prop :=
  ∀ (𝕂 : Type*) [RCLike 𝕂] (a b : ℝ),
  ∀ n : ℕ, intervalPoly 𝕂 a b n = Submodule.span 𝕂
    ((fun i : ℕ => intervalRestrict 𝕂 a b (X ^ i)) '' Set.Iic n)

end Expected
end JointExpansions.AN13
