import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.OrdinaryLocalizedHeat

noncomputable section
open scoped Manifold Topology ContDiff
open MeasureTheory Filter Set
open IndexGeometry.GEO12 IndexGeometry.GEO12.Geometry IndexGeometry.GEO12.RicciFlow
open IndexGeometry.GEO12.ReducedLength IndexGeometry.GEO12.LengthFirst
open IndexGeometry.GEO12.OrdinaryLocalizedHeat IndexGeometry.GEO12.OrdinaryDensity

namespace Specs.IndexGeometry.GEO12.OrdinaryInteriorMass
local instance (M : Manifold) : MeasurableSpace M := borel M

def interior : Prop :=
  ∀ (M : Manifold) (g : ℝ → RiemannianMetric M) (T C : ℝ),
  Closed M → 0 < T → IsFlow g (Ico 0 T) → TypeIBound g T C →
  ∀ (b : ℝ) (p : M), b ∈ Ioo 0 T → ∀ V : ∀ t, Volume (g t),
  LocalResidual g V b p →
  (∀ t, IsFiniteMeasure (V t).measure.μ) →
  (∀ t, (V t).measure.μ = (V b).measure.μ.withDensity
    (fun x => ENNReal.ofReal (ratio g b t x))) →
  (∀ t x, 0 < ratio g b t x) →
  ContinuousOn (fun z : ℝ × M => ratio g b z.1 z.2) (Ico 0 T ×ˢ univ) →
  (∀ t ∈ Ioo 0 b, ∀ x, HasDerivAt (fun u => ratio g b u x)
    (-scalar (g t) x * ratio g b t x) t) →
  (∀ t ∈ Ioo 0 b, ContinuousOn (density (b-t) (ordinary g b p t)) (connectedComponent p)) →
  MonotoneOn (mass g V b p) (Ioo 0 b)

end Specs.IndexGeometry.GEO12.OrdinaryInteriorMass
