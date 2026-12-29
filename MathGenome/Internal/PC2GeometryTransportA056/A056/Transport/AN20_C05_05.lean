import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.AN20_C05_05
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTStraightDisplacement
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTStraightPaths
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.AN20_C05_03
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.AN20_C03_06
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTPowerOptimum

open MeasureTheory A056.Transport
namespace A056.OT

theorem euclideanDisplacement : Spec.euclideanDisplacement :=
  straightDisplacement

theorem displacementOfGeodesic : Spec.displacementOfGeodesic := by
  intro d p hp h μ ν γ hγ
  obtain ⟨rfl, rfl, speed⟩ := hγ
  obtain ⟨P, marg, opt⟩ := representation h γ speed
  exact ⟨P.map Geo.endpoints, opt, fun t => (marg t).symm.trans (straightMarginal P t)⟩

theorem brenierGeodesic : Spec.brenierGeodesic := by
  intro d μ ν hac
  obtain ⟨uniq, _, T, hT, graph, _, potential⟩ :=
    brenier (μ := μ.law) (ν := ν.law) μ.2 ν.2 hac
  let π := graphLaw μ.law T hT.1.1
  have opt : IsPowerOptimal μ ν π := (isPowerOptimal_two_iff_half μ ν π).mpr graph
  obtain ⟨γ, laws, geo⟩ := euclideanDisplacement μ ν π opt
  refine ⟨T, hT, potential, γ, geo, ?_, ?_⟩
  · intro t
    rw [laws]
    apply Subtype.ext
    change (μ.law.toMeasure.map (fun x => (x, T x))).map (interpolatePoint t) =
      μ.law.toMeasure.map (fun x => (1 - (t : ℝ)) • x + (t : ℝ) • T x)
    exact Measure.map_map (continuous_interpolatePoint t).measurable
      (measurable_id.prodMk hT.1.1)
  · intro η hη
    obtain ⟨ρ, hρ, marg⟩ := displacementOfGeodesic (by norm_num) μ ν η hη
    have eq : ρ = π := uniq.unique ((isPowerOptimal_two_iff_half μ ν ρ).mp hρ) graph
    funext t
    apply Subtype.ext
    change (η t).law = (γ t).law
    rw [marg, eq, laws]

end A056.OT
