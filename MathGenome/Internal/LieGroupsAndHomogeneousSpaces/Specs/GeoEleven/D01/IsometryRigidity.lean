import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.RiemannianDefs

open scoped ContDiff Manifold

namespace Specs.GeoEleven.IsometryRigidity

open _root_.GeoEleven
open RiemannianDefs

/-- A global Riemannian isometry of a connected manifold without boundary is
determined by its value and differential at one point. -/
def eqOfFirstJetType : Prop :=
  ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ConnectedSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (g : RiemannianMetricData (M := M) 𝓘(ℝ, E))
    (f h : RiemannianIsometryValue g g) (p : M),
    f.val p = h.val p →
    (show E →L[ℝ] E from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f.val p) =
      (show E →L[ℝ] E from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) h.val p) →
    f = h

end Specs.GeoEleven.IsometryRigidity
