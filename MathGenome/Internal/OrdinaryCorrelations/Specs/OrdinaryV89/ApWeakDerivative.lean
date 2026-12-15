import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Weak derivatives on open real intervals (paper.tex, 5610–5618). -/

namespace OrdinaryV89.ApWeakDerivative

open Set MeasureTheory
open scoped ContDiff Topology Interval

/-- Weak derivative tested against smooth functions with compact support in the interval.
The integral can be taken over the whole line since the test and its derivative vanish
outside the interval. -/
def HasWeakDerivative {𝕜 : Type*} [RCLike 𝕜] (I : Set ℝ) (v g : ℝ → 𝕜) : Prop :=
  ∀ φ : ℝ → 𝕜, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ I →
    (∫ x, deriv φ x * v x) = -(∫ x, φ x * g x)

namespace Spec

def weakDerivativeZero : Prop :=
  ∀ {𝕜 : Type*} [RCLike 𝕜] {I : Set ℝ} {v : ℝ → 𝕜},
    IsOpen I → OrdConnected I → LocallyIntegrableOn v I →
    HasWeakDerivative I v 0 → ∃ C : 𝕜, v =ᵐ[volume.restrict I] fun _ ↦ C

def weakDerivativePrimitive : Prop :=
  ∀ {𝕜 : Type*} [RCLike 𝕜] {I : Set ℝ} {g : ℝ → 𝕜} {a : ℝ},
    IsOpen I → OrdConnected I → a ∈ I → LocallyIntegrableOn g I →
    LocallyIntegrableOn (fun x ↦ ∫ t in a..x, g t) I ∧
    HasWeakDerivative I (fun x ↦ ∫ t in a..x, g t) g

def weakDerivativeMul : Prop :=
  ∀ {𝕜 : Type*} [RCLike 𝕜] {I : Set ℝ} {b v g : ℝ → 𝕜},
    IsOpen I → ContDiffOn ℝ ∞ b I → LocallyIntegrableOn v I → LocallyIntegrableOn g I →
    HasWeakDerivative I v g →
    HasWeakDerivative I (fun x ↦ b x * v x) (fun x ↦ deriv b x * v x + b x * g x)

def firstOrderSolutions : Prop :=
  ∀ {𝕜 : Type*} [RCLike 𝕜] {I : Set ℝ} {v f : ℝ → 𝕜} {a : ℝ} (c : 𝕜),
    IsOpen I → OrdConnected I → a ∈ I → LocallyIntegrableOn v I → LocallyIntegrableOn f I →
    (HasWeakDerivative I v (fun x ↦ c * v x + f x) ↔
      ∃ C : 𝕜, v =ᵐ[volume.restrict I] fun x ↦
        NormedSpace.exp (x • c) * (C + ∫ t in a..x, NormedSpace.exp (t • (-c)) * f t))

end Spec

end OrdinaryV89.ApWeakDerivative
