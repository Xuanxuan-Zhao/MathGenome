import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KBusemann
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KSquare
import Mathlib.Topology.MetricSpace.Lipschitz

/-! The distance law and the uniqueness and translation of prescribed lines in C04.10. -/

namespace Geo05.KLineLawSpec

open SegmentSpec BusemannSpec KSquareSpec

universe u

def dist_sq_along_line : Prop :=
  ∀ {X : Type u} [MetricSpace X], ReverseSquaredDistanceComparison X →
    ∀ {b : X → ℝ}, LipschitzWith 1 b →
      ∀ {x : X} {α : GeodesicLine X}, PrescribedBusemannIncrease b x α →
        ∀ (z : X) (t : ℝ),
          dist z (α.val t) ^ 2 = dist z x ^ 2 + 2 * (b x - b z) * t + t ^ 2

def line_unique : Prop :=
  ∀ {X : Type u} [MetricSpace X], ReverseSquaredDistanceComparison X →
    ∀ {b : X → ℝ}, LipschitzWith 1 b →
      ∀ {x : X} {α β : GeodesicLine X},
        PrescribedBusemannIncrease b x α → PrescribedBusemannIncrease b x β → α = β

def exists_shifted_line : Prop :=
  ∀ {X : Type u} [MetricSpace X] {b : X → ℝ} {x : X} {α : GeodesicLine X},
    PrescribedBusemannIncrease b x α →
      ∀ s : ℝ, ∃ β : GeodesicLine X,
        PrescribedBusemannIncrease b (α.val s) β ∧
          ∀ t : ℝ, β.val t = α.val (s + t)

end Geo05.KLineLawSpec
