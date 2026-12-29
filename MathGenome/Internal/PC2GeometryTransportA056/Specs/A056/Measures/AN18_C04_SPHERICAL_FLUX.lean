import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.PerimeterData

open MeasureTheory Metric Filter Topology
namespace A056

def sphericalFluxSpec : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ {Ω s : Set (E n)}, IsOpen Ω → HasLocallyFinitePerimeter Ω s →
    ∀ {μ : Measure Ω} {ν : Ω → E n}, IsOutwardPolar s μ ν →
    ∀ x ∈ reducedBoundary μ ν, ∀ᶠ r : ℝ in 𝓝[>] 0,
      ENNReal.ofReal (c * r ^ n) ≤ euclideanVolume n (s ∩ ball x r) ∧
      ENNReal.ofReal (c * r ^ n) ≤ euclideanVolume n (ball x r \ s) ∧
      μ (Subtype.val ⁻¹' ball x r) ≤ ENNReal.ofReal (C * r ^ (n - 1))

end A056
