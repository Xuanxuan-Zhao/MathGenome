import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.GeodesicCriticalityCorners

set_option autoImplicit false


open SmoothManifolds (ModelKind)
open SmoothManifolds.AtlasData P202.MetricData P202.FirstVariationData
namespace Specs.Geo0701.C0110

universe u

/-- On a singleton time interval both functionals have zero first derivative
for every variation, with no regularity or positive-speed hypothesis. -/
def CollapsedVariations : Prop :=
  ∀ {n : ℕ} {kind : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n kind M} (g : RiemannianMetric S)
    (F : ℝ × ℝ → M) (a : ℝ),
    HasDerivAt (variedEnergy g F a a) 0 0 ∧
    HasDerivAt (variedLength g F a a) 0 0

/-- First variation on smooth segments and finite subdivisions, the energy
and regular length criticality criteria, the minimizing-curve conclusions,
and the length-energy inequality with constant-speed equality. -/
def FirstVariation : Prop :=
  P202Specs.Geometry.GeodesicCriticalityCorners.complete_first_variationType.{u} ∧
    CollapsedVariations.{u}

end Specs.Geo0701.C0110
