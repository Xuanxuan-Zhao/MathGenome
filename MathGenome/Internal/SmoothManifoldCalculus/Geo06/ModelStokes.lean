import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.ModelStokes
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.ExteriorDerivative
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.OrientedIntegration
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Integration.Stokes

/-! Coordinate Stokes and its application to a form supported in one chart. -/

set_option autoImplicit false

noncomputable section

namespace Geo06.ModelStokes

open Specs.Geo06.ModelStokes
open _root_.SmoothManifolds
open _root_.SmoothManifolds.BoundaryOrientationData

universe u

theorem local_stokes : local_stokesType :=
  LocalStokesResults.local_stokes

theorem left_endpoint_integral : left_endpoint_integralType :=
  LocalStokesResults.left_endpoint_integral

theorem chart_supported_stokes : chart_supported_stokesType.{u} := by
  intro n a M _ S C B hB o q hq c hc ω hω hcompact hs
  obtain ⟨A, _, _⟩ := Geo06.ExteriorDerivative.exists_smooth_calculus B
  let L := Specs.Geo06.TangentDifferential.differentialValue B S Subtype.val hB.1
  have hL := Geo06.TangentDifferential.differential_spec B S Subtype.val hB.1
  obtain ⟨η, ⟨hη, _⟩, _⟩ := StokesResults.derivative_top_form S C ω hω hcompact
  obtain ⟨β, hβ, _, _⟩ := StokesResults.boundary_top_form S C B A hB L hL ω hω hcompact
  refine ⟨η, β, ?_, hβ, ?_⟩
  · exact ExteriorDerivativeResults.derivative_unique C n ω _ _ hη
      (Geo06.ExteriorDerivative.chart_formula C n ω hω)
  · exact StokesResults.chart_supported_stokes local_stokes S C B A hB o q hq L hL
      _ _ (Geo06.OrientedIntegration.integral_spec o) (Geo06.OrientedIntegration.integral_spec q)
      ω hω hcompact c hc hs η hη β hβ

end Geo06.ModelStokes
