import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTMovementLimit

open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace A056.Transport
universe u

def Expected.minimizingMovement : Prop :=
  ∀ {Z : Type u} [MetricSpace Z] {F : Z → EReal} {x : Z},
    IsEnergy F → (∃ b : ℝ, ∀ y, (b : EReal) ≤ F y) →
    (∀ c : ℝ, IsCompact {y | F y ≤ (c : EReal)}) → F x ≠ ⊤ →
    LowerSemicontinuous (descendingSlope F) →
    StrongUpperGradient F (descendingSlope F) →
    (∀ τ : ℝ, 0 < τ → ∃ X, MinimizingSteps F x τ X) ∧
    ∀ (τ : ℕ → ℝ) (X : ℕ → ℕ → Z), (∀ j, 0 < τ j) →
      Tendsto τ atTop (𝓝 0) → (∀ j, MinimizingSteps F x (τ j) (X j)) →
      ∃ (φ : ℕ → ℕ) (f : ℝ → Z) (a : ℝ → ℝ),
        StrictMono φ ∧ StrictAnti (τ ∘ φ) ∧ Tendsto (τ ∘ φ) atTop (𝓝 0) ∧
        f 0 = x ∧ ContinuousOn f (Ici 0) ∧
        (∀ T : ℝ, TendstoUniformlyOn (fun j => meshCurve (X (φ j)) (τ (φ j)))
          f atTop (Icc 0 T)) ∧
        MemLp a 2 (volume.restrict (Ioi 0)) ∧
        (∀ s t : ℝ, 0 ≤ s → s ≤ t → IsACControl 2 f s t a ∧ AC2 f s t) ∧
        MaximalSlope F (descendingSlope F) f (Ici 0)

end A056.Transport
