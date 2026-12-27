import MathGenome.Internal.RealAnalysis.Specs.D11.Ch20.LinfinityDualBoundary

open MeasureTheory
open scoped ENNReal BoundedContinuousFunction
open Specs.D11.Ch20.LinfinityDualBoundary (unitSequence)

namespace Specs.JointAnalysis.AN03.C06_03

def bounded_sequences : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (a : ℕ → 𝕜),
  (∃ C : ℝ, ∀ n, ‖a n‖ ≤ C) ↔ ∃ b : ℕ →ᵇ 𝕜, ∀ n, b n = a n

def summable_sequences : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (g : ℕ → 𝕜),
  Summable (fun n => ‖g n‖) ↔
    ∃ G : Lp 𝕜 1 (Measure.count : Measure ℕ), ∀ n, G n = g n

def reverse_endpoint : Prop := ∀ (𝕜 : Type) [RCLike 𝕜]
    [MeasurableSpace 𝕜] [BorelSpace 𝕜],
  ∃ E : (ℕ →ᵇ 𝕜) ≃ₗᵢ[𝕜] Lp 𝕜 ∞ (Measure.count : Measure ℕ),
    (∀ a n, E a n = a n) ∧
    ∃ Λ : (ℕ →ᵇ 𝕜) →L[𝕜] 𝕜,
      ‖Λ‖ = 1 ∧ Λ (BoundedContinuousFunction.const ℕ 1) = 1 ∧
      (∀ n, Λ (unitSequence 𝕜 n) = 0) ∧
      (∀ a : ℕ →ᵇ 𝕜, (∀ n, 0 ≤ RCLike.re (a n)) → 0 ≤ RCLike.re (Λ a)) ∧
      (∀ a : ℕ →ᵇ 𝕜, (∀ n, RCLike.im (a n) = 0) → RCLike.im (Λ a) = 0) ∧
      ∀ g : ℕ → 𝕜, Summable (fun n => ‖g n‖) →
        (∀ a : ℕ →ᵇ 𝕜, Summable (fun n => ‖a n * g n‖)) ∧
        ¬ (∀ a : ℕ →ᵇ 𝕜, Λ a = ∑' n, a n * g n)

end Specs.JointAnalysis.AN03.C06_03
