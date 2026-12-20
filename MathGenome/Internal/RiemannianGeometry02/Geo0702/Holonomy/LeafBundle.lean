import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.ImmersedGroup
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.LeafInducedConnection

import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.LeafInducedConnection
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.LeafPrincipalCharts
set_option autoImplicit false

namespace Geo0702.Holonomy.LeafBundle

open Specs.Geo0702.Holonomy.LeafBundle (LeafBundleExists)
open Specs.Geo0702.Holonomy.LeafInducedConnection (LeafInducedConnectionExists)
open Specs.Geo0702.Holonomy.LeafPrincipalCharts (LeafPrincipalChartsExists)

universe u v

/-- Equip each accessible orbit with the radial principal charts and the induced
connection on that same bundle. -/
theorem leafBundleExists_conditional
    (inducedConnection : LeafInducedConnectionExists.{u, v})
    (principalCharts : LeafPrincipalChartsExists.{u, v}) : LeafBundleExists.{u, v} := by
  intro n r M _ _ S ι E _ _ _ B g C hC
  obtain ⟨L, H, F, ω, X, horbit⟩ :=
    ImmersedGroup.immersedGroupExists.{u, v} g C hC
  refine ⟨L, H, F, ω, X, ?_⟩
  intro u₀
  obtain ⟨D, hlift, hreach, hproj, hfiber, ⟨K⟩⟩ := horbit u₀
  obtain ⟨Q⟩ := principalCharts hC X u₀ D K hlift hproj
  refine ⟨D, hlift, hreach, hproj, hfiber, K, ⟨?_⟩⟩
  exact
    { bundle := Q.bundle
      dimension_eq := Q.dimension_eq
      manifold_eq := Q.manifold_eq
      projection := Q.projection
      action := Q.action
      fiber_torsor := Q.fiber_torsor
      horizontal := inducedConnection hC X u₀ D K Q
      radial_charts := Q.radial_charts }

end Geo0702.Holonomy.LeafBundle

universe v8_closure_6e4e2da23e2acdbb_u0 v8_closure_6e4e2da23e2acdbb_u1
theorem _root_.«Geo0702».«Holonomy».«LeafBundle».«leafBundleExists» : _root_.«Specs».«Geo0702».«Holonomy».«LeafBundle».«LeafBundleExists».{v8_closure_6e4e2da23e2acdbb_u0, v8_closure_6e4e2da23e2acdbb_u1} :=
  @_root_.«Geo0702».«Holonomy».«LeafBundle».«leafBundleExists_conditional».{v8_closure_6e4e2da23e2acdbb_u0, v8_closure_6e4e2da23e2acdbb_u1} (@_root_.«Geo0702».«Holonomy».«LeafInducedConnection».«exists_leafInducedConnection».{v8_closure_6e4e2da23e2acdbb_u0, v8_closure_6e4e2da23e2acdbb_u1}) (@_root_.«Geo0702».«Holonomy».«LeafPrincipalCharts».«exists_leafPrincipalCharts».{v8_closure_6e4e2da23e2acdbb_u0, v8_closure_6e4e2da23e2acdbb_u1})
