import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.C0109
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.DivergenceGreen

/-! Density, scalar calculus, and Green identities for C01.09. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace Geo0701.C0109

open Specs.Geo0701.C0109
open P202.Geometry

universe u

theorem density_coordinates : densityCoordinatesType.{u} := by
  intro n a M _ S g K c hc p
  have h := RiemannianVolume.density_coordinates g K c hc p
  rw [GreenDivergenceCore.CoordinateForms.gramMatrix_eq_metricMatrix g K c hc p] at h
  exact h

theorem density_overlap_jacobian : densityOverlapJacobianType.{u} :=
  RiemannianVolume.density_overlap_jacobian

theorem volume_form_coordinates : volumeFormCoordinatesType.{u} := by
  intro n a M _ S g o s hs K c hc p
  have h := RiemannianVolume.volumeForm_coordinates g o s hs K c hc p
  rw [GreenDivergenceCore.CoordinateForms.gramMatrix_eq_metricMatrix g K c hc p] at h
  exact h

theorem boundary_geometry : boundaryGeometryType.{u} := by
  intro n a M _ S g
  obtain ⟨b⟩ := DivergenceGreen.boundary_geometry_exists g
  have h := RiemannianVolume.density_properties b.metric
  exact ⟨b, h.2.1, h.2.2.2.1⟩

theorem scalar_calculus : scalarCalculusType.{u} :=
  DivergenceGreen.scalar_calculus

theorem divergence_theorem : divergenceTheoremType.{u} :=
  DivergenceGreen.divergence_theorem

theorem divergence_compact : divergenceCompactType.{u} :=
  DivergenceGreen.divergence_compact

theorem green_first : greenFirstType.{u} :=
  DivergenceGreen.green_first

theorem green_second : greenSecondType.{u} :=
  DivergenceGreen.green_second

theorem divergence_boundaryless : divergenceBoundarylessType.{u} :=
  DivergenceGreen.divergence_boundaryless

theorem green_first_boundaryless : greenFirstBoundarylessType.{u} :=
  DivergenceGreen.green_first_boundaryless

end Geo0701.C0109
