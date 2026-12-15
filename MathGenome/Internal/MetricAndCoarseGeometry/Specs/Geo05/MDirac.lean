import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MCouplings
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Segments
import Mathlib.MeasureTheory.Measure.DiracProba

/-! The Dirac embedding and its action on segments in D03.07. -/

open MeasureTheory unitInterval

universe u

namespace Geo05.Specs.MDirac

open MCouplings

def diracType :=
  ∀ {X : Type u} [MeasurableSpace X], X → wassersteinSpaceValue X

noncomputable def diracValue : diracType.{u} :=
  fun {X} [MeasurableSpace X] x => (wassersteinEquivValue X).symm (diracProba x)

def couplingIff : Prop :=
  ∀ {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (x y : X) (π : ProbabilityMeasure (X × X)),
    π ∈ couplingsValue (diracProba x) (diracProba y) ↔ π = diracProba (x, y)

def w2Dirac : Prop :=
  ∀ {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    (x y : X), w2Value (diracProba x) (diracProba y) = dist x y

/-- The metric is specified by its distance on the shared Wasserstein law copy. -/
def isometryDirac : Prop :=
  ∀ {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    (m : MetricSpace (wassersteinSpaceValue X)),
    (∀ a b : wassersteinSpaceValue X,
      @Dist.dist _ m.toPseudoMetricSpace.toDist a b =
        w2Value (wassersteinEquivValue X a) (wassersteinEquivValue X b)) →
    letI : MetricSpace (wassersteinSpaceValue X) := m
    Isometry (diracValue : X → wassersteinSpaceValue X)

def diracSegmentExists : Prop :=
  ∀ {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    (m : MetricSpace (wassersteinSpaceValue X)),
    (∀ a b : wassersteinSpaceValue X,
      @Dist.dist _ m.toPseudoMetricSpace.toDist a b =
        w2Value (wassersteinEquivValue X a) (wassersteinEquivValue X b)) →
    letI : MetricSpace (wassersteinSpaceValue X) := m
    ∀ {x y : X} (p : SegmentSpec.GeodesicSegment x y),
      ∃ q : SegmentSpec.GeodesicSegment (diracValue x) (diracValue y),
        ∀ t : I, q.val t = diracValue (p.val t)

end Geo05.Specs.MDirac
