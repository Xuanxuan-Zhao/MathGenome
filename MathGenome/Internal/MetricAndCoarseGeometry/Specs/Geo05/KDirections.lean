import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KLowerAngles
import Mathlib.Topology.MetricSpace.Completion

set_option autoImplicit false

noncomputable section

namespace Geo05.DirectionSpec

open GermSpec UniformSpace

universe u

variable {X : Type u} [MetricSpace X] {p : X} {k : ℝ}

/-- Existence of the angle pseudometric on the original geodesic germs. -/
def AngleMetricExists (k : ℝ) (p : X) : Prop :=
  ∃ m : PseudoMetricSpace (GeodesicGerm p), ∀ g h,
    @dist _ m.toDist g h = germAngle k g h ∧ @dist _ m.toDist g h ∈ Set.Icc 0 Real.pi

@[instance_reducible] def anglePseudoMetric (h : AngleMetricExists k p) : PseudoMetricSpace (GeodesicGerm p) :=
  Classical.choose h

/-- The metric quotient of the germs by inseparability for the angle pseudometric. -/
abbrev AngleQuotient (h : AngleMetricExists k p) : Type u :=
  letI := anglePseudoMetric h
  SeparationQuotient (GeodesicGerm p)

/-- The space of directions at the basepoint. -/
def SpaceOfDirections (h : AngleMetricExists k p) : Type u :=
  letI := anglePseudoMetric h
  Completion (AngleQuotient h)

instance directionsMetric (h : AngleMetricExists k p) : MetricSpace (SpaceOfDirections h) :=
  letI := anglePseudoMetric h
  inferInstanceAs (MetricSpace (Completion (AngleQuotient h)))

/-- The canonical map sends a germ to its angle class and then to the completion. -/
def toDirection (h : AngleMetricExists k p) (g : GeodesicGerm p) : SpaceOfDirections h :=
  letI := anglePseudoMetric h
  ((SeparationQuotient.mk g : AngleQuotient h) : Completion (AngleQuotient h))

def angleMetricExistsType :=
  ∀ {X : Type u} [MetricSpace X], ℝ → X → Prop

def anglePseudoMetricType :=
  ∀ {X : Type u} [MetricSpace X] {p : X} {k : ℝ},
    AngleMetricExists k p → PseudoMetricSpace (GeodesicGerm p)

def directionCarrierType :=
  ∀ {X : Type u} [MetricSpace X] {p : X} {k : ℝ}, AngleMetricExists k p → Type u

def toDirectionType :=
  ∀ {X : Type u} [MetricSpace X] {p : X} {k : ℝ} (h : AngleMetricExists k p),
    GeodesicGerm p → SpaceOfDirections h

def angleMetricOfLocallyCBBType : Prop :=
  ∀ {X : Type u} [MetricSpace X] {k : ℝ},
    SegmentSpec.Geodesic X → ComparisonSpec.locallyCBB k X →
    ∀ p : X, AngleMetricExists k p

def anglePseudoMetricDistType : Prop :=
  ∀ {X : Type u} [MetricSpace X] {p : X} {k : ℝ} (h : AngleMetricExists k p)
    (g g' : GeodesicGerm p),
    @dist _ (anglePseudoMetric h).toDist g g' = germAngle k g g' ∧
      @dist _ (anglePseudoMetric h).toDist g g' ∈ Set.Icc 0 Real.pi

def angleQuotientEqType : Prop :=
  ∀ {X : Type u} [MetricSpace X] {p : X} {k : ℝ} (h : AngleMetricExists k p)
    (g g' : GeodesicGerm p),
    letI := anglePseudoMetric h
    (SeparationQuotient.mk g : AngleQuotient h) = SeparationQuotient.mk g' ↔
      germAngle k g g' = 0

def toDirectionDistType : Prop :=
  ∀ {X : Type u} [MetricSpace X] {p : X} {k : ℝ} (h : AngleMetricExists k p)
    (g g' : GeodesicGerm p),
    dist (toDirection h g) (toDirection h g') = germAngle k g g'

def toDirectionEqType : Prop :=
  ∀ {X : Type u} [MetricSpace X] {p : X} {k : ℝ} (h : AngleMetricExists k p)
    (g g' : GeodesicGerm p), toDirection h g = toDirection h g' ↔ germAngle k g g' = 0

def denseRangeToDirectionType : Prop :=
  ∀ {X : Type u} [MetricSpace X] {p : X} {k : ℝ} (h : AngleMetricExists k p),
    DenseRange (toDirection h)

def directionsDistMemType : Prop :=
  ∀ {X : Type u} [MetricSpace X] {p : X} {k : ℝ} (h : AngleMetricExists k p)
    (ξ η : SpaceOfDirections h),
    dist ξ η ∈ Set.Icc 0 Real.pi

def directionsCompleteType : Prop :=
  ∀ {X : Type u} [MetricSpace X] {p : X} {k : ℝ} (h : AngleMetricExists k p),
    CompleteSpace (SpaceOfDirections h)

def directionsIsEmptyType : Prop :=
  ∀ {X : Type u} [MetricSpace X] {p : X} {k : ℝ} (h : AngleMetricExists k p),
    IsEmpty (GeodesicGerm p) → IsEmpty (SpaceOfDirections h)

end Geo05.DirectionSpec
