import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KSquare
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KHingeMono

/-! The angle bounds obtained from reverse squared-distance comparison in C04.08. -/

open Set unitInterval

namespace Geo05.ReverseAdjacentSpec

open GermSpec

universe u
variable {X : Type u} [MetricSpace X]

/-- The two representatives agree initially with the two arclength directions
of the same segment at its interior parameter `m`. -/
def AlongOppositeSides {x y : X} (γ : SegmentSpec.GeodesicSegment x y) (m : I)
    (a b : GermRepresentative (γ.val m)) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ s ∈ Ioc 0 ε, ∃ l r : I,
    ((m : ℝ) - (l : ℝ)) * dist x y = s ∧
    ((r : ℝ) - (m : ℝ)) * dist x y = s ∧
    a.point s = γ.val l ∧ b.point s = γ.val r

def lowerSideComparisonType : Prop :=
  ∀ {X : Type u} [MetricSpace X],
    KSquareSpec.ReverseSquaredDistanceComparison X → SideLowerSpec.lowerSideComparison 0 X

def jointAngleType : Prop :=
  ∀ {X : Type u} [MetricSpace X] {p : X},
    KSquareSpec.ReverseSquaredDistanceComparison X →
    ∀ (a b : GermRepresentative p) {s t : ℝ},
      s ∈ Ioc 0 a.length → t ∈ Ioc 0 b.length →
      let θ := germAngle 0 a.toGerm b.toGerm
      HasHingeAngle 0 a b θ ∧ HasGermAngle 0 a.toGerm b.toGerm θ ∧
        hingeComparisonAngle 0 a b (s, t) ≤ θ

def germAnglesType : Prop :=
  ∀ {X : Type u} [MetricSpace X] {p : X},
    KSquareSpec.ReverseSquaredDistanceComparison X →
    (∀ g h : GeodesicGerm p, HasGermAngle 0 g h (germAngle 0 g h)) ∧
    (∀ g h j : GeodesicGerm p,
      germAngle 0 g j ≤ germAngle 0 g h + germAngle 0 h j)

def adjacentAngleSumType : Prop :=
  ∀ {X : Type u} [MetricSpace X] {x y : X},
    KSquareSpec.ReverseSquaredDistanceComparison X →
    ∀ (γ : SegmentSpec.GeodesicSegment x y) (m : I)
      (a b c : GermRepresentative (γ.val m)),
      AlongOppositeSides γ m a b →
      germAngle 0 a.toGerm c.toGerm + germAngle 0 b.toGerm c.toGerm ≤ Real.pi

end Geo05.ReverseAdjacentSpec
