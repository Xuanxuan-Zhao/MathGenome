import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Surface.SurfaceGeometry
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Volume

set_option autoImplicit false
noncomputable section

namespace Specs.Geo0702.Surface.C0513

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.BoundaryData
open P202.ConnectionData P202.CurvatureData P202.LeviCivitaData P202.MetricData
open P202.SurfaceBoundaryData
open P202Specs.EulerPoincare P202Specs.GlobalGaussBonnet
open Specs.Geo0702.Surface.SurfaceGeometry
open MeasureTheory Set

universe u

/-- The area integral uses the metric density. Every presentation of the
intrinsic boundary gives the same arc-length formula with the same Euler
characteristic. In particular the formula on a closed surface has only the
area term, and on the empty surface the Euler characteristic vanishes. -/
def GaussBonnetFormula {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold 2 a M} (g : RiemannianMetric S)
    (C : Connection (tangentBundle S)) (R : CurvatureTensor S) : Prop :=
  let μ := Specs.Geo0702.Core.Volume.measureValue g
  letI : MeasurableSpace M := borel M
  isAreaMeasureValue g μ ∧
    Integrable (gaussianCurvatureValue g R) μ ∧
    Nonempty (BoundaryPresentation g) ∧
    ∃ hχ : HomologyFiniteType ℚ M,
      (∀ B : BoundaryPresentation g,
        (∀ i, IntervalIntegrable (B.curvatureIntegrand C i) volume
          (B.arc i).left (B.arc i).right) ∧
        (∫ p, gaussianCurvatureValue g R p ∂μ) + boundaryCurvatureIntegralValue B C =
          2 * Real.pi * (topologicalEuler M hχ : ℝ)) ∧
      (intrinsicBoundary S = ∅ →
        (∫ p, gaussianCurvatureValue g R p ∂μ) =
          2 * Real.pi * (topologicalEuler M hχ : ℝ)) ∧
      (IsEmpty M → topologicalEuler M hχ = 0)

def CompactGaussBonnet : Prop :=
  ∀ {a : ModelKind} {M : Type u} [TopologicalSpace M] [CompactSpace M]
    (S : SmoothManifold 2 a M) (g : RiemannianMetric S)
    (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ R : CurvatureTensor S, RepresentsCurvature C R → GaussBonnetFormula g C R

/-- The formula applies to the geometry determined by the given metric. -/
def MetricGaussBonnet : Prop :=
  ∀ {a : ModelKind} {M : Type u} [TopologicalSpace M] [CompactSpace M]
    (S : SmoothManifold 2 a M) (g : RiemannianMetric S),
    ∃ C : Connection (tangentBundle S), IsLeviCivita g C ∧
      ∃ R : CurvatureTensor S, RepresentsCurvature C R ∧ GaussBonnetFormula g C R

/-- On an open boundary arc, the density is the pairing of the curvature
vector with the inward unit normal times metric speed. Reversing the
parametrization reverses its unit tangent and gives the same density at
the corresponding point. -/
def BoundaryDensityEitherTangent : Prop :=
  ∀ {a : ModelKind} {M : Type u} [TopologicalSpace M] {S : SmoothManifold 2 a M}
    {g : RiemannianMetric S} (C : Connection (tangentBundle S))
    (hC : IsLeviCivita g C) (B : BoundaryPresentation g) (i : Fin B.count)
    (s : ℝ) (hs : -s ∈ Ioo (B.arc i).left (B.arc i).right),
    let c := B.arc i
    let b := B.side i (-s) hs
    let p := c.curve (-s)
    let N := boundaryNormal g b
    IsInwardUnitNormal g p (scalarDerivative S b.definingFunction p) N ∧
      B.curvatureIntegrand C i (-s) = inwardBoundaryCurvatureValue C g hC c (-s) b *
        c.speed (-s) ∧
      B.curvatureIntegrand C i (-s) =
        pairing g p
          (curvatureVector C g (c.curve ∘ Neg.neg)
            (unitTangent g (c.curve ∘ Neg.neg) (fun t => -c.velocity (-t)))
            (fun t => tangentNorm g (c.curve (-t)) (-c.velocity (-t))) s)
          N * tangentNorm g p (-c.velocity (-s))

end Specs.Geo0702.Surface.C0513
