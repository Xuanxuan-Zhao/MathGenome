import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.ProductFactor
import MathGenome.Internal.RiemannianGeometry01.Geo0701.ProductDistances
import MathGenome.Internal.RiemannianGeometry01.Geo0701.ProductCurvature
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.BonnetMyers
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.KillingHopf

set_option autoImplicit false

namespace Geo0701.ProductFactor

open SmoothManifolds.TangentData
open P202.CompletenessData P202.RicciData
open P202.Geometry

universe u

theorem factor_properties : Geo0701Specs.ProductFactor.factor_properties.{u} := by
  intro m N M _ _ _ S g P h A k hprod e he hcomplete C R hC hR hRic
  let : ConnectedSpace (ℝ × N) := e.symm.surjective.connectedSpace e.symm.continuous
  have hcompleteProduct : LengthMetricComplete h := by
    obtain ⟨d, htop, hdist, hdcomplete⟩ := hcomplete
    obtain ⟨dProduct, htopProduct, hdistProduct, hdProductComplete⟩ :=
      KillingHopf.complete_metric_of_homeomorph e d htop hdcomplete
    exact ⟨dProduct, htopProduct,
      fun p q => (hdistProduct p q).trans ((hdist (e p) (e q)).trans (he.2.2 p q)),
      hdProductComplete⟩
  refine ⟨ProductDistances.connected_factor hprod,
    ProductDistances.complete_factor hprod hcompleteProduct, ?_⟩
  intro D Q hD hQ
  obtain ⟨B, hB, _⟩ := LeviCivita.exists_unique h
  obtain ⟨T, hT, _⟩ := CurvatureAlgebra.tensor_exists_unique B
  apply ProductCurvature.nonnegativeRicci S g P h hprod B D hB hD T Q hT hQ
  intro p v
  rw [BonnetMyers.localIsometry_ricci h k B C hB hC T R hT hR e he.1 p v v]
  exact hRic _ _

end Geo0701.ProductFactor
