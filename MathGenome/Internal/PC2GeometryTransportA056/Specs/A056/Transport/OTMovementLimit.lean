import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTDiscreteDissipation
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTWeakControls
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTCurveCompactness

open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace A056.Transport
universe u

def Expected.movementLimit : Prop :=
  ∀ {Z : Type u} [MetricSpace Z] {F : Z → EReal} {x : Z}
    {τ : ℕ → ℝ} {X : ℕ → ℕ → Z},
    IsEnergy F → (∀ y, 0 ≤ F y) →
    (∀ c : ℝ, IsCompact {y | F y ≤ (c : EReal)}) → F x ≠ ⊤ →
    LowerSemicontinuous (descendingSlope F) →
    (∀ j, 0 < τ j) → Tendsto τ atTop (𝓝 0) →
    (∀ j, MinimizingSteps F x (τ j) (X j)) →
    ∃ (φ : ℕ → ℕ) (f : ℝ → Z) (a : ℝ → ℝ),
      StrictMono φ ∧ f 0 = x ∧ ContinuousOn f (Ici 0) ∧
      (∀ T : ℝ, TendstoUniformlyOn (fun j => meshCurve (X (φ j)) (τ (φ j)))
        f atTop (Icc 0 T)) ∧
      (∀ j, MemLp (meshSpeed (X (φ j)) (τ (φ j))) 2 (volume.restrict (Ioi 0))) ∧
      WeakControlLimit (volume.restrict (Ioi 0))
        (fun j => meshSpeed (X (φ j)) (τ (φ j))) a ∧
      (∀ s t : ℝ, 0 ≤ s → s ≤ t → IsACControl 2 f s t a ∧ AC2 f s t ∧
        (∀ᵐ r ∂volume.restrict (Ioo s t), metricSpeed f (Icc s t) r ≤ a r)) ∧
      (∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), descendingSlope F (f t) ≤
        liminf (fun j => ENNReal.ofReal (meshSlope F (X (φ j)) (τ (φ j)) t)) atTop)

end A056.Transport
