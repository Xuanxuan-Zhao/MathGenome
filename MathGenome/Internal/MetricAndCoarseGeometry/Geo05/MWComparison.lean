import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MDirac
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MWLower
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MDisplacement
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KLowerSide
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KLowerConverse
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KLowerTriangles
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MWComparison

/-! Flat lower comparison on a compact geodesic space and its Wasserstein space. -/

set_option autoImplicit false

namespace Geo05.WassersteinSpace

universe u

variable {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]

/-- The Dirac map reflects the squared-distance lower comparison because it
preserves both distances and the parameter on every base segment. -/
private theorem reverseComparison_base
    (h : ReverseSquaredDistanceComparison (WassersteinSpace X)) :
    ReverseSquaredDistanceComparison X := by
  intro z a b p t
  obtain ⟨q, hq⟩ := exists_dirac_segment inferInstance dist_eq_w2 p
  have hdist := isometry_iff_dist_eq.mp
    (dirac_isometry : Isometry (dirac : X → WassersteinSpace X))
  simpa only [hq t, hdist] using h (dirac z) q t

variable [Nonempty X]

/-- D03.07 for the canonical quadratic Wasserstein metric. -/
theorem comparison (hX : Geodesic X) :
    Isometry (dirac : X → WassersteinSpace X) ∧
    (ReverseSquaredDistanceComparison (WassersteinSpace X) ↔
      ReverseSquaredDistanceComparison X) ∧
    (LowerTriangleComparison (WassersteinSpace X) ↔ LowerTriangleComparison X) ∧
    (CBB 0 (WassersteinSpace X) ↔ CBB 0 X) := by
  have hW := geodesic hX
  have hsquare : ReverseSquaredDistanceComparison (WassersteinSpace X) ↔
      ReverseSquaredDistanceComparison X :=
    ⟨reverseComparison_base, fun h =>
      reverseSquaredDistanceComparison hX h (instMetricSpace (X := X)) dist_eq_w2⟩
  have htriangle :=
    (reverseSquaredDistanceComparison_iff_lowerTriangleComparison hW).symm.trans
      (hsquare.trans (reverseSquaredDistanceComparison_iff_lowerTriangleComparison hX))
  exact ⟨dirac_isometry, hsquare, htriangle,
    ⟨fun h => cbb_zero_of_reverseSquaredDistanceComparison hX
        (hsquare.mp (reverseSquaredDistanceComparison_of_cbb_zero h)),
      fun h => cbb_zero_of_reverseSquaredDistanceComparison hW
        (hsquare.mpr (reverseSquaredDistanceComparison_of_cbb_zero h))⟩⟩

/-- The same comparisons for any metric on the law copy with distance given by
quadratic transport. -/
theorem comparison_of_dist_eq_w2 : Specs.MWComparison.comparison.{u} := by
  intro X _ _ _ _ _ hX m hm
  have hm' : m = (inferInstance : MetricSpace (WassersteinSpace X)) :=
    MetricSpace.ext (congrArg Dist.mk (funext fun a => funext fun b => hm a b))
  subst m
  exact comparison hX

end Geo05.WassersteinSpace
