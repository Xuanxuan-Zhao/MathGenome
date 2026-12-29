import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.AN20_C06_10
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTJKOCompactness
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTJKOAC
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTJKOPDE

open MeasureTheory Filter Set Topology

namespace A056.OT.JKO

theorem jko_limit : Spec.jko_limit := by
  intro n V m τ hV hC hbot htop hpos hτ
  constructor
  · exact Classical.axiomOfChoice fun j =>
      (unique_sequence (V := V) (m := m) (τ := τ j)
        ⟨hV, hC, hpos j, hbot, htop⟩).exists
  intro μ hμ
  constructor
  · obtain ⟨φ, g, hφ, hc, hu⟩ := curve_subsequence hμ hτ
    exact ⟨φ, g, hφ, hu, hc⟩
  intro φ g hφ hu
  have hs : ∀ j, IsSequence V ((τ ∘ φ) j) m ((μ ∘ φ) j) := fun j => hμ (φ j)
  have hz : Tendsto (τ ∘ φ) atTop (𝓝 0) := hτ.comp hφ.tendsto_atTop
  -- Evaluate the uniform estimate on [0,t] at its right endpoint.
  have hp : ∀ t : ℝ, 0 ≤ t →
      Tendsto (fun j => (curve ((τ ∘ φ) j) ((μ ∘ φ) j) t).law) atTop (𝓝 (g t).law) := by
    intro t ht
    apply narrow_of_bl
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hu t ε hε] with j hj
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (blDist_nonneg _ _)]
    exact hj t ⟨ht, le_rfl⟩
  obtain ⟨_, hm, he⟩ := curve_limit_bounds (g := fun t => (g t).law) hs hp
  refine ⟨(limitPDE (g := fun t => (g t).law) hs hz hp).2, ?_, hm,
    limit_ac2 (f := g) hs hz hp⟩
  exact fun t ht => ⟨(he t ht).2.1, (he t ht).2.2.1⟩

end A056.OT.JKO
