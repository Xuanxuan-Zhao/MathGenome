import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KModels
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Segments

set_option autoImplicit false

open scoped ENNReal Topology
open unitInterval

namespace Geo05.ComparisonSpec

open Specs.Geo05.KModels

universe u

variable {X : Type u} [MetricSpace X]

def modelSideDistanceType :=
  ∀ {X : Type u} [MetricSpace X], ℝ → (Fin 3 → X) → Fin 3 → Fin 3 → I → I → ℝ

/-- Model distance between arclength fractions on two labelled sides.
For distinct sides, the incoming side is measured backwards from the common vertex. -/
noncomputable def modelSideDistance (k : ℝ) (v : Fin 3 → X)
    (i j : Fin 3) (s t : I) : ℝ :=
  let adjacent (r : Fin 3) (a b : I) :=
    sidePointDistanceValue k (dist (v (r + 1)) (v r))
      (dist (v (r + 1)) (v (r + 1 + 1))) (dist (v r) (v (r + 1 + 1)))
      (1 - (a : ℝ)) (b : ℝ)
  if i = j then sameSideDistanceValue (dist (v i) (v (i + 1))) (s : ℝ) (t : ℝ)
  else if i + 1 = j then adjacent i s t
  else adjacent j t s

def upperComparisonType :=
  ∀ {X : Type u} [MetricSpace X], ℝ → SegmentSpec.GeodesicTriangle X → Prop

/-- Upper comparison for all side points of one chosen geodesic triangle. -/
def upperComparison (k : ℝ) (T : SegmentSpec.GeodesicTriangle X) : Prop :=
  ∀ (i j : Fin 3) (s t : I),
    dist (T.side i |>.val s) (T.side j |>.val t) ≤ modelSideDistance k T.v i j s t

def curvatureBoundType := ℝ → (X : Type u) → [MetricSpace X] → Prop

/-- Geodesic existence below the comparison radius and upper comparison
for all geodesic triangles below twice that radius in perimeter. -/
def cat (k : ℝ) (X : Type u) [MetricSpace X] : Prop :=
  (∀ x y : X, ENNReal.ofReal (dist x y) < DValue k →
    Nonempty (SegmentSpec.GeodesicSegment x y)) ∧
  ∀ T : SegmentSpec.GeodesicTriangle X,
    ENNReal.ofReal T.perimeter < 2 * DValue k → upperComparison k T

def cbbOnType := ∀ {X : Type u} [MetricSpace X], ℝ → Set X → Prop

/-- The three-angle inequality on quadruples in a subset, with ambient distances. -/
def cbbOn (k : ℝ) (U : Set X) : Prop :=
  ∀ p x y z : X, p ∈ U → x ∈ U → y ∈ U → z ∈ U →
    angleDefinedValue k (dist p x) (dist p y) (dist x y) →
    angleDefinedValue k (dist p y) (dist p z) (dist y z) →
    angleDefinedValue k (dist p z) (dist p x) (dist z x) →
    comparisonAngleValue k (dist p x) (dist p y) (dist x y) +
      comparisonAngleValue k (dist p y) (dist p z) (dist y z) +
      comparisonAngleValue k (dist p z) (dist p x) (dist z x) ≤ 2 * Real.pi

/-- The three-angle inequality on all of the space. -/
def cbb (k : ℝ) (X : Type u) [MetricSpace X] : Prop :=
  cbbOn k (Set.univ : Set X)

/-- Each point has a neighborhood satisfying the ambient three-angle inequality. -/
def locallyCBB (k : ℝ) (X : Type u) [MetricSpace X] : Prop :=
  ∀ p : X, ∃ U : Set X, U ∈ 𝓝 p ∧ cbbOn k U

def modelSideDistance_next : Prop :=
  ∀ {X : Type u} [MetricSpace X] (k : ℝ) (v : Fin 3 → X) (i : Fin 3) (s t : I),
    modelSideDistance k v i (i + 1) s t =
      sidePointDistanceValue k (dist (v (i + 1)) (v i))
        (dist (v (i + 1)) (v (i + 1 + 1))) (dist (v i) (v (i + 1 + 1)))
        (1 - (s : ℝ)) (t : ℝ)

def modelSideDistance_comm : Prop :=
  ∀ {X : Type u} [MetricSpace X] (k : ℝ) (v : Fin 3 → X) (i j : Fin 3) (s t : I),
    modelSideDistance k v i j s t = modelSideDistance k v j i t s

def dist_sameSide : Prop :=
  ∀ {X : Type u} [MetricSpace X] (k : ℝ) (T : SegmentSpec.GeodesicTriangle X)
    (i : Fin 3) (s t : I),
    dist (T.side i |>.val s) (T.side i |>.val t) = modelSideDistance k T.v i i s t

def upperComparison_iff_cyclic : Prop :=
  ∀ {X : Type u} [MetricSpace X] (k : ℝ) (T : SegmentSpec.GeodesicTriangle X),
    upperComparison k T ↔ ∀ (i : Fin 3) (s t : I),
      dist (T.side i |>.val s) (T.side (i + 1) |>.val t) ≤
        modelSideDistance k T.v i (i + 1) s t

def cat_iff_unitSegment : Prop :=
  ∀ {X : Type u} [MetricSpace X] (k : ℝ),
    cat k X ↔ (∀ x y : X, ENNReal.ofReal (dist x y) < DValue k →
        Nonempty (SegmentSpec.UnitSegment x y)) ∧
      ∀ T : SegmentSpec.GeodesicTriangle X,
        ENNReal.ofReal T.perimeter < 2 * DValue k → upperComparison k T

end Geo05.ComparisonSpec
