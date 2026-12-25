import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_PathLayerIncidence
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_PathLayerCoordinates
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_PathLayerDualDifferential

import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_PathLayerIncidence
/-! Conditional assembly of the based path filtration. -/

open CategoryTheory

universe u

namespace JointGeometry.PathLayers

theorem transport_conditional : Specs.Expected.transport.{u} :=
  transportCore

/-- Dualize the cellular boundary using the same disk probes that normalize
the cohomology coordinates. -/
theorem layers_conditional
    (incidence : IncidenceSpecs.exists_incidenceCoordinates.{u}) : Specs.Expected.layers.{u} := by
  intro n hn B hB
  let : PathConnectedSpace B.toBasedSpace := hB.2.2.1 (Nat.succ_pos n)
  obtain ⟨g, b, l, e, hg, hbasis, hl, hnormalize, hboundary⟩ := incidence n hn B hB
  refine ⟨g, b, l, e, hg, hbasis, hl, pathLayerCohomology_zero B, hnormalize, ?_⟩
  intro p
  have hb := tripleChains_shortExact (𝟙 B.space) p
  have hp := tripleChains_shortExact (Specs.endpoint B) p
  have he := tripleCochains_shortExact (Specs.endpoint B) p
  refine ⟨hb, he, ?_⟩
  intro q x i
  let a := (b p).repr (Specs.layerBoundary (𝟙 B.space) p hb (b (p + 1) i))
  exact cellularCoboundary_of_probeBoundary B p q hp he g l e hnormalize i a
    (hboundary p q hb hp i) x

theorem convergence_conditional : Specs.Expected.convergence.{u} :=
  convergenceCore

end JointGeometry.PathLayers

universe v8_closure_f7641f1780cc76e5_u0
theorem _root_.«JointGeometry».«PathLayers».«convergence» : _root_.«JointGeometry».«PathLayers».«Specs».«Expected».«convergence».{v8_closure_f7641f1780cc76e5_u0} :=
  @_root_.«JointGeometry».«PathLayers».«convergence_conditional».{v8_closure_f7641f1780cc76e5_u0}
theorem _root_.«JointGeometry».«PathLayers».«layers» : _root_.«JointGeometry».«PathLayers».«Specs».«Expected».«layers».{v8_closure_f7641f1780cc76e5_u0} :=
  @_root_.«JointGeometry».«PathLayers».«layers_conditional».{v8_closure_f7641f1780cc76e5_u0} (@_root_.«JointGeometry».«PathLayers».«exists_incidenceCoordinates».{v8_closure_f7641f1780cc76e5_u0})
theorem _root_.«JointGeometry».«PathLayers».«transport» : _root_.«JointGeometry».«PathLayers».«Specs».«Expected».«transport».{v8_closure_f7641f1780cc76e5_u0} :=
  @_root_.«JointGeometry».«PathLayers».«transport_conditional».{v8_closure_f7641f1780cc76e5_u0}
