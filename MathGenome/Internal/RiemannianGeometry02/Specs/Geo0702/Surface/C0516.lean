import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Surface.PlaneRegions

open Set Topology

namespace Geo0702.Surface.C0516.Spec

open P202Specs.EulerPoincare (HomologyFiniteType)
open P202Specs.PlanarRegionTopology (Plane ComplementData BoundaryOrientationConclusion)
open Geo0702.Surface.PlaneRegions.Spec

/-- C05.16 in terms of the canonical planar domain and its compact closure. -/
def planarRegionEuler : Prop :=
  ∀ R : planarRegionValue,
    ∃ h : HomologyFiniteType ℚ (carrierValue R),
      topologicalEulerValue (carrierValue R) h = 2 - (R.boundaryCount : ℤ) ∧
        ∃ S : ComplementData R, BoundaryOrientationConclusion R S.sides

/-- The same conclusion when the given curves describe the frontier of the
closure. The resulting region uses its interior and keeps the given curves. -/
def planarClosureEuler : Prop :=
  ∀ (U : Set Plane), IsOpen U → IsConnected U → IsCompact (closure U) →
    ∀ (b : ℕ), 1 ≤ b → ∀ c : Fin b → regularJordanCurveValue,
      Pairwise (fun i j => Disjoint (traceValue (c i)) (traceValue (c j))) →
      frontier (closure U) = ⋃ i, traceValue (c i) →
      locallyOneSidedValue (interior (closure U)) →
      (∃ h : HomologyFiniteType ℚ (closure U),
        topologicalEulerValue (closure U) h = 2 - (b : ℤ)) ∧
      ∃ (R : planarRegionValue) (hb : R.boundaryCount = b),
        R.domain = interior (closure U) ∧
        (∀ i : Fin b, R.curve (Fin.cast hb.symm i) = c i) ∧
        ∃ S : ComplementData R, BoundaryOrientationConclusion R S.sides

end Geo0702.Surface.C0516.Spec
