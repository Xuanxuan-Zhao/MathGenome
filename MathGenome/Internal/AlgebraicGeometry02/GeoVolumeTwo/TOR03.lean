import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.TOR03
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ToricSmooth
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ToricProper

namespace GeoVolumeTwo.TOR03
open Toric
universe u

theorem criteria : TOR03Spec.criteria.{u} := by
  intro k _ _ N _ Δ A
  exact ⟨ToricSmooth.fan A.toAtlas, ToricProper.completeness A⟩

theorem subdivision : TOR03Spec.subdivision.{u} := by
  intro k _ _ N _ Δ Θ A B sub
  refine ⟨ToricCharts.maps A B (RingHom.id k) LinearMap.id ?_,
    ToricProper.subdivision A B sub⟩
  intro σ hσ
  obtain ⟨τ, hτ, incl⟩ := sub.1 σ hσ
  refine ⟨τ, hτ, ?_⟩
  rw [realMap, LinearMap.baseChange_id]
  exact fun _ hx => incl hx

end GeoVolumeTwo.TOR03
