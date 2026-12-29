import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open MeasureTheory Filter Set
open scoped Topology

namespace A056.Transport

/-- Weak convergence tested against all real L² functions, with its
finite-measure integral and local energy consequences. -/
def WeakControlLimit (μ : Measure ℝ) (u : ℕ → ℝ → ℝ) (a : ℝ → ℝ) : Prop :=
  MemLp a 2 μ ∧ (∀ᵐ t ∂μ, 0 ≤ a t) ∧
  (∀ v : ℝ → ℝ, MemLp v 2 μ →
    Tendsto (fun n => ∫ t, u n t * v t ∂μ) atTop (𝓝 (∫ t, a t * v t ∂μ))) ∧
  (∀ s : Set ℝ, MeasurableSet s → μ s < ⊤ →
    Tendsto (fun n => ∫ t in s, u n t ∂μ) atTop (𝓝 (∫ t in s, a t ∂μ))) ∧
  (∀ s : Set ℝ, MeasurableSet s →
    (∫ t in s, a t ^ 2 ∂μ) ≤ liminf (fun n => ∫ t in s, u n t ^ 2 ∂μ) atTop)

namespace Specs

def weakControls : Prop :=
  ∀ (S : Set ℝ) (u : ℕ → ℝ → ℝ),
    (∀ n, MemLp (u n) 2 (volume.restrict S)) →
    (∀ n, ∀ᵐ t ∂volume.restrict S, 0 ≤ u n t) →
    (∃ C : ℝ, ∀ n, (∫ t in S, u n t ^ 2) ≤ C) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ a, WeakControlLimit (volume.restrict S) (u ∘ φ) a

def localWeakControls : Prop :=
  ∀ (u : ℕ → ℝ → ℝ),
    (∀ T : ℝ, 0 ≤ T → ∀ n, MemLp (u n) 2 (volume.restrict (Icc 0 T))) →
    (∀ T : ℝ, 0 ≤ T → ∀ n, ∀ᵐ t ∂volume.restrict (Icc 0 T), 0 ≤ u n t) →
    (∀ T : ℝ, 0 ≤ T → ∃ C : ℝ, ∀ n, (∫ t in Icc 0 T, u n t ^ 2) ≤ C) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ a, ∀ T : ℝ, 0 ≤ T →
      WeakControlLimit (volume.restrict (Icc 0 T)) (u ∘ φ) a

end Specs
end A056.Transport
