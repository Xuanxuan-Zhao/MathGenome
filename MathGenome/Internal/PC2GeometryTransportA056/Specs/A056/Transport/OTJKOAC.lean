import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTJKOData
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTACData

open MeasureTheory Filter Set Topology
namespace A056.OT.JKO.Spec

/-- The AC² control condition with distance W₂, for even pointwise narrow limits. -/
def limit_ac2 : Prop :=
  ∀ {n : ℕ} {V : E n → ℝ} {m : Law n} {τ : ℕ → ℝ}
    {μ : ℕ → ℕ → Law n} {f : ℝ → Law n},
    (∀ i, IsSequence V (τ i) m (μ i)) →
    Tendsto τ atTop (𝓝 0) →
    (∀ t : ℝ, 0 ≤ t →
      Tendsto (fun i => (curve (τ i) (μ i) t).law) atTop (𝓝 (f t).law)) →
    ∀ a b : ℝ, 0 ≤ a → a ≤ b → ∃ g : ℝ → ℝ,
      MemLp g 2 (volume.restrict (Ioo a b)) ∧
      (∀ᵐ r ∂volume.restrict (Ioo a b), 0 ≤ g r) ∧
      ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
        Wp (f s) (f t) ≤ ∫ r in s..t, g r

end A056.OT.JKO.Spec
