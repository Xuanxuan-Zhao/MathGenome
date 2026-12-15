import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Segments

/-! Squared-distance comparison predicates from C04.02 and C04.06. -/

open unitInterval

namespace Geo05.KSquareSpec

universe u

variable {X : Type u} [MetricSpace X]

def SquaredDistanceComparison (X : Type u) [MetricSpace X] : Prop :=
  ∀ (z : X) {a b : X} (p : SegmentSpec.GeodesicSegment a b) (t : I),
    dist z (p.val t) ^ 2 ≤
      (1 - (t : ℝ)) * dist z a ^ 2 + (t : ℝ) * dist z b ^ 2 -
        (t : ℝ) * (1 - (t : ℝ)) * dist a b ^ 2

def MidpointComparison (X : Type u) [MetricSpace X] : Prop :=
  ∀ (z : X) {a b : X} (p : SegmentSpec.GeodesicSegment a b),
    dist z (p.val ⟨1 / 2, by norm_num⟩) ^ 2 ≤
      (dist z a ^ 2 + dist z b ^ 2) / 2 - dist a b ^ 2 / 4

def ReverseSquaredDistanceComparison (X : Type u) [MetricSpace X] : Prop :=
  ∀ (z : X) {a b : X} (p : SegmentSpec.GeodesicSegment a b) (t : I),
    (1 - (t : ℝ)) * dist z a ^ 2 + (t : ℝ) * dist z b ^ 2 -
        (t : ℝ) * (1 - (t : ℝ)) * dist a b ^ 2 ≤
      dist z (p.val t) ^ 2

/-- The vertex and the entire segment lie in the domain, and all distances are ambient. -/
def ReverseSquaredDistanceComparisonOn (U : Set X) : Prop :=
  ∀ (z : X), z ∈ U → ∀ {a b : X}, a ∈ U → b ∈ U →
    ∀ (p : SegmentSpec.GeodesicSegment a b), (∀ s : I, p.val s ∈ U) →
      ∀ t : I,
        (1 - (t : ℝ)) * dist z a ^ 2 + (t : ℝ) * dist z b ^ 2 -
            (t : ℝ) * (1 - (t : ℝ)) * dist a b ^ 2 ≤
          dist z (p.val t) ^ 2

def ComparisonType := ∀ (X : Type u) [MetricSpace X], Prop

def ComparisonOnType := ∀ {X : Type u} [MetricSpace X], Set X → Prop

end Geo05.KSquareSpec
