import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KComparison
import Mathlib.Topology.Homotopy.Contractible

/-! The geodesic contraction of a CAT(0) space to a prescribed center. -/

set_option autoImplicit false

open unitInterval

namespace Geo05.KContractibleSpec

universe u

/-- The segments towards a center give a jointly continuous contraction
which fixes that center throughout. -/
def geodesicContraction : Prop :=
  ∀ {X : Type u} [MetricSpace X], ComparisonSpec.cat 0 X → ∀ o : X,
    ∃ H : X × I → X, Continuous H ∧
      (∀ (x : X) (p : SegmentSpec.GeodesicSegment x o) (t : I), H (x, t) = p.val t) ∧
      (∀ x : X, H (x, 0) = x) ∧
      (∀ x : X, H (x, 1) = o) ∧
      (∀ t : I, H (o, t) = o)

/-- A nonempty CAT(0) metric space is contractible. -/
def contractibleSpace : Prop :=
  ∀ {X : Type u} [MetricSpace X] [Nonempty X], ComparisonSpec.cat 0 X → ContractibleSpace X

/-- An empty metric space satisfies the comparison predicate and fails to be contractible. -/
def emptyBoundary : Prop :=
  ∀ (X : Type u) [MetricSpace X] [IsEmpty X],
    ComparisonSpec.cat 0 X ∧ ¬ ContractibleSpace X

end Geo05.KContractibleSpec
