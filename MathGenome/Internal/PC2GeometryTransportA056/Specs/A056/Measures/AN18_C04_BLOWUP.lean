import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.PerimeterLimit
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.BVJumps

open MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace CompactlySupported
namespace A056

/-- Blow-up at each reduced point, tested on every compact window and
against all compactly supported continuous scalar tests in every direction. -/
def perimeterBlowupSpec : Prop :=
  ∀ {n : ℕ} [NeZero n] {Ω s : Set (E n)}, IsOpen Ω →
    HasLocallyFinitePerimeter Ω s → ∀ {μ : Measure Ω} {ν : Ω → E n},
    IsOutwardPolar s μ ν → ∀ x ∈ reducedBoundary μ ν,
    let e := reducedNormal μ ν x
    let m := (H ((n - 1 : ℕ) : ℝ)).restrict {z : E n | ⟪z,e⟫ = 0}
    let u := characteristic {z : E n | ⟪z,e⟫ < 0}
    (∀ K : Set (E n), IsCompact K →
      Tendsto (fun r => ∫ z in K, ‖characteristic (η x r '' s) z - u z‖ ∂volume)
        (𝓝[>] 0) (𝓝 0)) ∧
    VaguelyConverges (𝓝[>] 0) (blowUp (n-1) (μ.map Subtype.val) x) m ∧
    (∀ (v : E n) (f : C_c(E n, ℝ)),
      Tendsto (fun r => (r ^ (n-1))⁻¹ *
        ∫ y, f (η x r y.val) * ⟪v,ν y⟫ ∂μ) (𝓝[>] 0)
        (𝓝 (⟪v,e⟫ * ∫ z, f z ∂m))) ∧
    hasDensity (n-1) (μ.map Subtype.val) x 1 ∧
    Tendsto (fun r => volume (s ∩ Metric.ball x r) / volume (Metric.ball x r))
      (𝓝[>] 0) (𝓝 (1/2 : ℝ≥0∞))

end A056
