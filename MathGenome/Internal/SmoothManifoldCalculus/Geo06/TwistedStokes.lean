import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.TwistedStokes
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.TwistedBoundaryCover
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.TwistedStokesIntegral
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.DensityCoverIntegral
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.OutwardFirstOrientation
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.TwistedFormsOnOrientationCover

import MathGenome.Internal.SmoothManifoldCalculus.Geo06.TwistedBoundaryCover
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.TwistedStokesIntegral
set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace Geo06.TwistedStokes

open Specs.Geo06.TwistedStokes

universe u

/-- Transfer the child comparison to the parent specification using the same rays. -/
theorem boundaryComparison_conditional
    (compareBoundary : Specs.Geo06.TwistedBoundaryCover.boundaryComparisonType.{u}) :
    boundaryComparisonType.{u} := by
  intro n a M _ S B hB P Q o q ho hq D hD t ht
  obtain ⟨R, F, h, hmap, hdeck, horientation, hpullback⟩ :=
    @compareBoundary n a M _ S B hB P Q o q ho hq D hD t ht
  let comparison : OutwardRayEquiv B := ⟨R.ray, R.neg, R.positive⟩
  refine ⟨comparison, F, h, ?_, hdeck, horientation, ?_⟩
  · intro z
    exact hmap z
  · intro k β
    exact hpullback β

/-- Apply the integral reduction to the outward-first restriction on the boundary. -/
theorem stokes_conditional
    (compareBoundary : Specs.Geo06.TwistedBoundaryCover.boundaryComparisonType.{u})
    (integralComparison :
      Specs.Geo06.TwistedStokesIntegral.stokes_of_boundary_comparisonType.{u}) :
    stokesType.{u} := by
  intro n a M _ S C B hB I hI J hJ β hβ hcompact
  obtain ⟨P, o, ho⟩ := Geo06.TwistedFormsOnOrientationCover.exists_cover S
  obtain ⟨Q, q, hq⟩ := Geo06.TwistedFormsOnOrientationCover.exists_cover B
  obtain ⟨⟨D, _, _, hD⟩, inducedOrientation⟩ :=
    Geo06.OutwardFirstOrientation.boundary_orientation P.manifold o
  obtain ⟨t, ⟨ht, _⟩, _⟩ := inducedOrientation D hD
  obtain ⟨R, F, _, _, _, hF, hpullback⟩ :=
    @boundaryComparison_conditional compareBoundary n a M _ S B hB P Q o q ho hq D hD t ht
  obtain ⟨η, μ, ν, hη, hμ, hν, hEq⟩ :=
    @integralComparison Geo06.DensityCoverIntegral.integral_eq_half_cover
      n a M _ S C B hB P Q o q ho hq D hD t ht F hF I hI J hJ β hβ hcompact
      (restrictValue hB R β) (hpullback β)
  exact ⟨R, η, μ, ν, hη, hμ, hν, hEq⟩

end Geo06.TwistedStokes

universe v8_closure_6a63a4eff1fd1a59_u0
theorem _root_.«Geo06».«TwistedStokes».«boundaryComparison» : _root_.«Specs».«Geo06».«TwistedStokes».«boundaryComparisonType».{v8_closure_6a63a4eff1fd1a59_u0} :=
  @_root_.«Geo06».«TwistedStokes».«boundaryComparison_conditional».{v8_closure_6a63a4eff1fd1a59_u0} (@_root_.«Geo06».«TwistedBoundaryCover».«boundaryComparison».{v8_closure_6a63a4eff1fd1a59_u0})
theorem _root_.«Geo06».«TwistedStokes».«stokes» : _root_.«Specs».«Geo06».«TwistedStokes».«stokesType».{v8_closure_6a63a4eff1fd1a59_u0} :=
  @_root_.«Geo06».«TwistedStokes».«stokes_conditional».{v8_closure_6a63a4eff1fd1a59_u0} (@_root_.«Geo06».«TwistedBoundaryCover».«boundaryComparison».{v8_closure_6a63a4eff1fd1a59_u0}) (@_root_.«Geo06».«TwistedStokesIntegral».«stokes_of_boundary_comparison».{v8_closure_6a63a4eff1fd1a59_u0})
