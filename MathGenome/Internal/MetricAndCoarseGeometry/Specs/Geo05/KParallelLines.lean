import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KBusemann

/-! Existence of the prescribed lines in the splitting argument of C04.10. -/

namespace Geo05.ParallelLineSpec

open unitInterval

universe u

/-- An affine positive Busemann function has a unit-speed line of increase
through each point of a proper geodesic metric space. -/
def exists_prescribed_busemann_line : Prop :=
  ∀ {X : Type u} [MetricSpace X] [ProperSpace X],
    SegmentSpec.Geodesic X → ∀ (γ : SegmentSpec.GeodesicLine X),
      (∀ {x y : X} (p : SegmentSpec.GeodesicSegment x y) (t : I),
        BusemannSpec.busemannPlus γ (p.val t) =
          (1 - (t : ℝ)) * BusemannSpec.busemannPlus γ x +
            (t : ℝ) * BusemannSpec.busemannPlus γ y) →
      ∀ x : X, ∃ α : SegmentSpec.GeodesicLine X,
        BusemannSpec.PrescribedBusemannIncrease (BusemannSpec.busemannPlus γ) x α

end Geo05.ParallelLineSpec
