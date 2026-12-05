import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.OrdinaryStokes
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.ModelStokes
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.OutwardFirstOrientation

/-! Global Stokes for compactly supported C¹ forms on ordinary manifolds. -/

set_option autoImplicit false

namespace Geo06.OrdinaryStokes

open Specs.Geo06.OrdinaryStokes
open SmoothManifolds.BoundaryData

universe u

theorem stokes_on_natural_boundary : stokes_on_natural_boundaryType.{u} := by
  intro n a M _ S C o B hB q hq ω hω hcompact
  obtain ⟨A, _, _⟩ := Geo06.ExteriorDerivative.exists_smooth_calculus B
  let L := Specs.Geo06.TangentDifferential.differentialValue B S Subtype.val hB.1
  have hL := Geo06.TangentDifferential.differential_spec B S Subtype.val hB.1
  obtain ⟨η, β, hη, _, hβ, hstokes⟩ :=
    SmoothManifolds.StokesResults.stokes S C B A hB o q hq L hL _ _
      (Geo06.OrientedIntegration.integral_spec o) (Geo06.OrientedIntegration.integral_spec q)
      ω hω hcompact
  refine ⟨η, β, ?_, hβ, hstokes⟩
  exact SmoothManifolds.ExteriorDerivativeResults.derivative_unique C n ω _ _ hη
    (Geo06.ExteriorDerivative.chart_formula C n ω hω)

theorem stokes : stokesType.{u} := by
  intro n a M _ S C o ω hω hcompact
  obtain ⟨⟨B, hA, hmax, hB⟩, horientation⟩ := Geo06.OutwardFirstOrientation.boundary_orientation S o
  obtain ⟨q, hq, _⟩ := (horientation B hB).exists
  exact ⟨B, hB, q, hA, hmax, hq, stokes_on_natural_boundary S C o B hB q hq ω hω hcompact⟩

theorem compact_support : compact_supportType.{u} := by
  intro n a M _ _ S ω
  exact isClosed_closure.isCompact

theorem empty_boundary_integral : empty_boundary_integralType.{u} := by
  intro n a M _ S B q hempty β
  have h : IsEmpty (intrinsicBoundary S) :=
    ⟨fun p => Set.eq_empty_iff_forall_notMem.mp hempty p.val p.property⟩
  exact @Geo06.OrientedIntegration.empty_integral _ _ _ _ h B q _
    (Geo06.OrientedIntegration.integral_spec q) β

end Geo06.OrdinaryStokes
