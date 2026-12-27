import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.C03_01
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.C01_10

noncomputable section
namespace JointAnalysis.AN07.RapidSequences
open ExpandedFA.P1

variable (𝕜 : Type*) [RCLike 𝕜]
abbrev H := lp (fun _ : ℕ => 𝕜) 2

/-- Index n represents coordinate n+1. Row k stores the weighted coordinates
of a sequence in the ordinary Hilbert space, with row zero the sequence itself. -/
def rapid : Submodule 𝕜 (ℕ → H 𝕜) where
  carrier := {x | ∀ k n : ℕ, x k n = ((n : 𝕜) + 1)^k * x 0 n}
  zero_mem' := by intro k n; change (0 : 𝕜) = _ * 0; rw [mul_zero]
  add_mem' := by
    intro x y hx hy k n
    change x k n + y k n = _ * (x 0 n + y 0 n)
    rw [hx k n, hy k n, mul_add]
  smul_mem' := by
    intro a x hx k n
    change a * x k n = _ * (a * x 0 n)
    rw [hx k n, mul_left_comm]

abbrev S := ↥(rapid 𝕜)
def row (k : ℕ) : S 𝕜 →ₗ[𝕜] H 𝕜 :=
  (LinearMap.proj k).comp (rapid 𝕜).subtype

def p (k : ℕ) : Seminorm 𝕜 (S 𝕜) :=
  (normSeminorm 𝕜 (H 𝕜)).comp (row 𝕜 k)

namespace Spec

def Representation : Prop :=
  ∀ (𝕜 : Type*) [RCLike 𝕜],
    Function.Injective (row 𝕜 0) ∧
    (∀ x : ℕ → 𝕜, (∃ y : S 𝕜, ⇑(row 𝕜 0 y) = x) ↔
      ∀ k : ℕ, Memℓp (fun n : ℕ => ((n : 𝕜) + 1)^k * x n) 2) ∧
    ∀ k (x : S 𝕜), p 𝕜 k x =
      Real.sqrt (∑' n : ℕ, ((n : ℝ) + 1)^(2*k) * ‖row 𝕜 0 x n‖^2)

def Frechet : Prop :=
  ∀ (𝕜 : Type*) [RCLike 𝕜], WithSeminorms (p 𝕜) ∧ FrechetSpace 𝕜 (S 𝕜)

/-- In weighted coordinates the completion map has dense image containing
every finite sequence and pulls the complete Hilbert norm back to p_k. -/
def Completions : Prop :=
  ∀ (𝕜 : Type*) [RCLike 𝕜], CompleteSpace (H 𝕜) ∧
    ∀ k, (∀ x, ‖row 𝕜 k x‖ = p 𝕜 k x) ∧ DenseRange (row 𝕜 k) ∧
      ∀ z : H 𝕜, Set.Finite {n | z n ≠ 0} → ∃ x, row 𝕜 k x = z

end Spec
end JointAnalysis.AN07.RapidSequences
