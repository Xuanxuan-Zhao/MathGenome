import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_UpperHalfSpace
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_LorentzDistance

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace JointGeometry.UpperGeodesicsSpecs

open P202.HalfSpaceData (HalfSpace)
open SmoothManifolds.AtlasData
open P202.ConnectionData P202.LeviCivitaData P202.MetricData
open SpaceFormSpecs (Hyperboloid IsInducedHyperboloidMetric IsGeodesicLine)

/-- The whole vertical line of horizontal coordinate `a` in the upper half-plane. -/
def vertical (a : ℝ) : Set (HalfSpace 1) :=
  {q | q.val.1 0 = a}

/-- The part of the circle with center `(a, 0)` and radius `r` in the upper half-plane. -/
def semicircle (a r : ℝ) : Set (HalfSpace 1) :=
  {q | (q.val.1 0 - a) ^ 2 + q.val.2 ^ 2 = r ^ 2}

namespace Expected

def verticalType := ℝ → Set (HalfSpace 1)
def verticalValue : verticalType := vertical

def semicircleType := ℝ → ℝ → Set (HalfSpace 1)
def semicircleValue : semicircleType := semicircle

/-- Under the paper's upper half-plane isometry, the complete geodesic images
are exactly the full vertical lines and positive-radius upper semicircles. -/
def geodesicLine_image_iffType : Prop :=
  ∀ {S : SmoothManifold 2 .euclidean (Hyperboloid 2)}
    {g : RiemannianMetric S} {C : Connection (tangentBundle S)},
    P202.ModelPolarData.HasProjectionChart S → IsInducedHyperboloidMetric g → IsLeviCivita g C →
    ∀ e : HalfSpace 1 ≃ Hyperboloid 2,
      (∀ q, (e q).val = UpperHalfSpaceSpecs.forward q.val) →
      ∀ L : Set (HalfSpace 1),
        IsGeodesicLine g C (e '' L) ↔
          (∃ a : ℝ, L = vertical a) ∨
          (∃ a r : ℝ, 0 < r ∧ L = semicircle a r)

end Expected
end JointGeometry.UpperGeodesicsSpecs
