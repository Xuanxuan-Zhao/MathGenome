import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.UniformSpace.UniformConvergence

open Filter Set Topology

/-- Only the restrictions of the curves to nonnegative times matter. -/
def Specs.A056.Transport.curveCompactness.{u} : Prop :=
  ∀ {Z : Type u} [MetricSpace Z] (τ : ℕ → ℝ) (f : ℕ → ℝ → Z),
    (∀ j, 0 < τ j) → Tendsto τ atTop (𝓝 0) →
    (∀ T : ℝ, 0 < T → ∃ K : Set Z, IsCompact K ∧
      ∀ j, ∀ t ∈ Icc 0 T, f j t ∈ K) →
    (∀ T : ℝ, 0 < T → ∃ C : ℝ, ∀ j, ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T,
      dist (f j t) (f j s) ≤ C * Real.sqrt (|t - s| + 2 * τ j)) →
    ∃ (φ : ℕ → ℕ) (g : ℝ → Z), StrictMono φ ∧ ContinuousOn g (Ici 0) ∧
      ∀ T : ℝ, TendstoUniformlyOn (f ∘ φ) g atTop (Icc 0 T)
