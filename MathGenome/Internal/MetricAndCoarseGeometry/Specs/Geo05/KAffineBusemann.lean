import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KBusemann
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KSquare

/-! Segment convexity and affineness of the line Busemann functions in C04.10. -/

open unitInterval

namespace Geo05.KAffineBusemannSpec

universe u

def busemann_plus_convex : Prop :=
  ∀ {X : Type u} [MetricSpace X], KSquareSpec.ReverseSquaredDistanceComparison X →
    ∀ (γ : SegmentSpec.GeodesicLine X) {a b : X}
      (p : SegmentSpec.GeodesicSegment a b) (t : I),
      BusemannSpec.busemannPlus γ (p.val t) ≤
        (1 - (t : ℝ)) * BusemannSpec.busemannPlus γ a +
          (t : ℝ) * BusemannSpec.busemannPlus γ b

def busemann_minus_convex : Prop :=
  ∀ {X : Type u} [MetricSpace X], KSquareSpec.ReverseSquaredDistanceComparison X →
    ∀ (γ : SegmentSpec.GeodesicLine X) {a b : X}
      (p : SegmentSpec.GeodesicSegment a b) (t : I),
      BusemannSpec.busemannMinus γ (p.val t) ≤
        (1 - (t : ℝ)) * BusemannSpec.busemannMinus γ a +
          (t : ℝ) * BusemannSpec.busemannMinus γ b

def busemann_sum_nonneg : Prop :=
  ∀ {X : Type u} [MetricSpace X], KSquareSpec.ReverseSquaredDistanceComparison X →
    ∀ (γ : SegmentSpec.GeodesicLine X) (x : X),
      0 ≤ BusemannSpec.busemannPlus γ x + BusemannSpec.busemannMinus γ x

def busemann_plus_eq_neg_minus : Prop :=
  ∀ {X : Type u} [MetricSpace X], KSquareSpec.ReverseSquaredDistanceComparison X →
    ∀ (γ : SegmentSpec.GeodesicLine X) (x : X),
      BusemannSpec.busemannPlus γ x = -BusemannSpec.busemannMinus γ x

def busemann_plus_affine : Prop :=
  ∀ {X : Type u} [MetricSpace X], KSquareSpec.ReverseSquaredDistanceComparison X →
    ∀ (γ : SegmentSpec.GeodesicLine X) {a b : X}
      (p : SegmentSpec.GeodesicSegment a b) (t : I),
      BusemannSpec.busemannPlus γ (p.val t) =
        (1 - (t : ℝ)) * BusemannSpec.busemannPlus γ a +
          (t : ℝ) * BusemannSpec.busemannPlus γ b

end Geo05.KAffineBusemannSpec
