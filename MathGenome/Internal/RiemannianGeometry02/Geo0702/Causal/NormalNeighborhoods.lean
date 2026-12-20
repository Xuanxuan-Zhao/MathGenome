import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.NormalNeighborhoods
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.TimeCharts
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.AuxMetric
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.NormalData
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.PseudoConnection
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.ConvexNormal
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.RadialInequality

set_option autoImplicit false

namespace Geo0702.Causal.NormalNeighborhoods

open Specs.Geo0702.Causal.NormalNeighborhoods
open Set

universe u

/-- The radial Gauss identities and radial time estimate hold on any convex
normal neighborhood of the Levi--Civita connection. -/
theorem radial_conclusions : RadialConclusionsType.{u} := by
  intro n M _ S g o C hC F U N
  refine ⟨fun p q => PseudoGauss.energy g.toPseudoMetric hC N p q, ?_⟩
  intro p c a b hc hm
  filter_upwards [RadialInequality.almost_everywhere N o p hC c a b hc hm] with t ht
  obtain ⟨_, hderiv, hbound, _⟩ := ht
  exact ⟨_, hderiv, hbound⟩

/-- For a prescribed auxiliary metric, the local normal construction can be
carried out inside a time chart and inside any prescribed open neighborhood. -/
theorem exists_for_metric : ExistsForMetricType.{u} := by
  intro n M _ S X h
  let g : Specs.Geo0702.Causal.Conventions.PseudoRiemannianMetric S :=
    ⟨X.metric.toPseudoMetric, ⟨1, X.metric.signature⟩⟩
  obtain ⟨C, hC, _⟩ := PseudoConnection.exists_unique g.toPseudoMetric
  obtain ⟨F, hF, _, _⟩ := AffineGeodesics.maximal_flow S C
  refine ⟨C, F, hC, hF, ?_⟩
  intro x O hO hxO
  obtain ⟨e, he, hx, hcompact, _, b, hb, hbound⟩ :=
    TimeCharts.existsTimeChart X.timeOrientation h x
  obtain ⟨U, hxU, hU, ⟨N⟩⟩ :=
    exists_convexNormalNeighborhood g C hC F hF h x (O ∩ e.source)
      (hO.inter e.open_source) ⟨hxO, hx⟩
  refine ⟨U, N, hxU, fun _ hq => (hU hq).1, ?_, ?_,
    radial_conclusions X.timeOrientation hC N⟩
  · exact ⟨e, he, fun _ hq => (hU hq).2, hcompact,
      ⟨0, lt_of_lt_of_le (by decide : 0 < 2) X.metric.dimension⟩, b, hb, hbound⟩
  · intro p
    obtain ⟨hmaps, hleft, hright, _⟩ := ConvexNormalNeighborhood.fiberInverseLaws N p
    exact ⟨hmaps, hleft, hright⟩

/-- The same neighborhoods exist without choosing an auxiliary metric in advance. -/
theorem exists_normal_neighborhoods : ExistsType.{u} := by
  intro n M _ S X
  obtain ⟨h⟩ := Geo0702.exists_riemannianMetric S
  exact ⟨h, exists_for_metric X h⟩

end Geo0702.Causal.NormalNeighborhoods
