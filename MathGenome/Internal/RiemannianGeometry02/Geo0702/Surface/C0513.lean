import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Surface.C0513
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Surface.SurfaceGeometry
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.Volume
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.Metric
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.GlobalGaussBonnet

set_option autoImplicit false
noncomputable section

namespace Geo0702.Surface.C0513

open Specs.Geo0702.Surface.C0513
open Geo0702.Surface.SurfaceGeometry
  (boundaryIntegral_eq_zero_of_empty_boundary inwardBoundaryCurvature_reverse)
open P202.SurfaceBoundaryData P202Specs.GlobalGaussBonnet
open P202Specs.EulerPoincare MeasureTheory

universe u

set_option linter.style.haveILetI false in
theorem gaussBonnet : CompactGaussBonnet.{u} := by
  intro a M _ _ S g C hC R hR
  letI : MeasurableSpace M := borel M
  obtain ⟨hB, μ, hμ, hK, hFormula⟩ :=
    P202.GlobalGaussBonnet.globalGaussBonnet S g C hC R hR
  have hμeq : μ = Geo0702.Volume.measure g :=
    Geo0702.Volume.measure_unique g μ hμ.1 hμ.2.1 hμ.2.2
  subst μ
  obtain ⟨B₀⟩ := hB
  obtain ⟨hχ, _⟩ := (hFormula B₀).2
  have hClosed (hBoundary : SmoothManifolds.BoundaryData.intrinsicBoundary S = ∅) :
      totalCurvature g R (Geo0702.Volume.measure g) =
        2 * Real.pi * (topologicalEuler M hχ : ℝ) := by
    obtain ⟨_, _, hEq⟩ := hFormula B₀
    rw [show B₀.curvatureIntegral C = 0 from
      boundaryIntegral_eq_zero_of_empty_boundary B₀ C hBoundary, add_zero] at hEq
    exact hEq
  refine ⟨hμ, hK, ⟨B₀⟩, hχ, ?_, hClosed, ?_⟩
  · intro B
    obtain ⟨hInt, _, hEq⟩ := hFormula B
    exact ⟨hInt, hEq⟩
  · intro hEmpty
    letI : IsEmpty M := hEmpty
    have hEq := hClosed (Set.eq_empty_of_isEmpty _)
    rw [totalCurvature, integral_of_isEmpty] at hEq
    have hχzero : (topologicalEuler M hχ : ℝ) = 0 :=
      (mul_eq_zero.mp hEq.symm).resolve_left (mul_ne_zero two_ne_zero Real.pi_ne_zero)
    exact_mod_cast hχzero

theorem gaussBonnet_of_metric : MetricGaussBonnet.{u} := by
  intro a M _ _ S g
  obtain ⟨C, hC, _⟩ := Geo0702.leviCivita_exists_unique g
  obtain ⟨R, hR, _⟩ := Geo0702.curvature_exists_unique C
  exact ⟨C, hC, R, hR, gaussBonnet S g C hC R hR⟩

theorem boundaryDensity_eitherTangent : BoundaryDensityEitherTangent.{u} := by
  intro a M _ S g C hC B i s hs
  have hDensity : B.curvatureIntegrand C i (-s) =
      inwardBoundaryCurvature C g hC (B.arc i) (-s) (B.side i (-s) hs) *
        (B.arc i).speed (-s) := by
    rw [BoundaryPresentation.curvatureIntegrand, dite_eq_left hs]
    rfl
  refine ⟨P202.Geometry.SurfaceBoundaryGeometry.geometricBoundary_normal g _, hDensity, ?_⟩
  rw [hDensity]
  rw [inwardBoundaryCurvature_reverse C g hC (B.arc i) s (B.side i (-s) hs) hs]
  rw [P202.Geometry.SmoothMetrics.tangentNorm_neg]
  rfl

end Geo0702.Surface.C0513
