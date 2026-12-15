import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApWeakDerivative
import Mathlib.MeasureTheory.Function.LpSeminorm.Defs

namespace OrdinaryV89.ApWeakOde.Spec

open Set MeasureTheory ApWeakDerivative
open scoped ContDiff

/-- A locally square-integrable weak solution of the factored equation has a smooth
classical representative. The formula includes the repeated characteristic root. -/
def classicalRepresentative : Prop :=
  ∀ {𝕜 : Type*} [RCLike 𝕜] {I : Set ℝ} {v g : ℝ → 𝕜} (c₁ c₂ : 𝕜),
    IsOpen I → OrdConnected I →
    (∀ K : Set ℝ, K ⊆ I → IsCompact K → MemLp v 2 (volume.restrict K)) →
    (∀ K : Set ℝ, K ⊆ I → IsCompact K → MemLp g 2 (volume.restrict K)) →
    HasWeakDerivative I v g →
    HasWeakDerivative I (fun x ↦ g x - c₂ * v x)
      (fun x ↦ c₁ * (g x - c₂ * v x)) →
    ∃ u : ℝ → 𝕜, v =ᵐ[volume.restrict I] u ∧ g =ᵐ[volume.restrict I] deriv u ∧
      ContDiff ℝ ∞ u ∧
      (∀ x ∈ I, HasDerivAt (fun t ↦ deriv u t - c₂ * u t)
        (c₁ * (deriv u x - c₂ * u x)) x) ∧
      ∃ A B : 𝕜, ∀ x : ℝ, u x =
        if c₁ = c₂ then NormedSpace.exp (x • c₂) * (A + x • B)
        else A * NormedSpace.exp (x • c₁) + B * NormedSpace.exp (x • c₂)

/-- Almost-everywhere vanishing on a nonempty open subinterval propagates throughout
the interval of the homogeneous weak equation. -/
def uniqueContinuation : Prop :=
  ∀ {𝕜 : Type*} [RCLike 𝕜] {I J : Set ℝ} {v g : ℝ → 𝕜} (c₁ c₂ : 𝕜),
    IsOpen I → OrdConnected I →
    (∀ K : Set ℝ, K ⊆ I → IsCompact K → MemLp v 2 (volume.restrict K)) →
    (∀ K : Set ℝ, K ⊆ I → IsCompact K → MemLp g 2 (volume.restrict K)) →
    HasWeakDerivative I v g →
    HasWeakDerivative I (fun x ↦ g x - c₂ * v x)
      (fun x ↦ c₁ * (g x - c₂ * v x)) →
    IsOpen J → OrdConnected J → J.Nonempty → J ⊆ I →
    v =ᵐ[volume.restrict J] 0 → v =ᵐ[volume.restrict I] 0

end OrdinaryV89.ApWeakOde.Spec
