import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GBodies

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace
namespace A056.Geometry.GBalancedApproxSpec

def balancedApprox : Prop :=
  ∀ {n : ℕ}, 2 ≤ n →
    ∀ (μ : Measure (Metric.sphere (0 : E n) 1)) [IsFiniteMeasure μ], μ ≠ 0 →
    (∫ u, (u : E n) ∂μ) = 0 →
    (∀ e : Metric.sphere (0 : E n) 1, 0 < μ {u | ⟪(u : E n), (e : E n)⟫ ≠ 0}) →
    ∃ (ν : ℕ → Measure (Metric.sphere (0 : E n) 1)) (c : ℝ), 0 < c ∧
      (∀ k, IsFiniteMeasure (ν k) ∧ (∫ u, (u : E n) ∂ν k) = 0 ∧
        ∃ (s : Finset (Metric.sphere (0 : E n) 1)) (w : Metric.sphere (0 : E n) 1 → ℝ),
          (∀ u ∈ s, 0 < w u) ∧
          ν k = ∑ u ∈ s, ENNReal.ofReal (w u) • Measure.dirac u ∧
          Submodule.span ℝ (Subtype.val '' (s : Set (Metric.sphere (0 : E n) 1))) = ⊤) ∧
      (∀ e : Metric.sphere (0 : E n) 1,
        c ≤ (∫ u, max ⟪(u : E n), (e : E n)⟫ 0 ∂μ) ∧
        ∀ k, c ≤ ∫ u, max ⟪(u : E n), (e : E n)⟫ 0 ∂ν k) ∧
      ∀ f : Metric.sphere (0 : E n) 1 → ℝ, Continuous f →
        Tendsto (fun k => ∫ u, f u ∂ν k) atTop (𝓝 (∫ u, f u ∂μ))

end A056.Geometry.GBalancedApproxSpec
