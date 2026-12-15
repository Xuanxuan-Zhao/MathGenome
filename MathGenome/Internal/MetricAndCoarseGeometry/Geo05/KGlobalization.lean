import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KShortHinges
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KHingeExtension
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KBadScales
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KAngleSum
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KGlobalization

set_option autoImplicit false

namespace Geo05

universe u

open BadScalesSpec (HasFailureAt)

private theorem hingeComparison_of_locallyCBB {X : Type u} [MetricSpace X] [CompleteSpace X]
    (hgeo : Geodesic X) (hlocal : LocallyCBB 0 X) (x a b : X) (H : Hinge x a b) :
    H.SatisfiesComparison := by
  apply allHingesSatisfyComparison _ _ x a b H
  · intro p
    obtain ⟨ε, hε, hshort⟩ := ShortHinges.exists_radius hlocal p
    refine ⟨ε, hε, ?_⟩
    rintro q hq ⟨y, c, d, J, hEndpoint, hLength, hFail⟩
    apply (Hinge.failsComparison_iff_not J).mp hFail
    apply hshort J _ hLength
    rcases hEndpoint with rfl | rfl
    · exact Or.inl hq
    · exact Or.inr hq
  · intro p ell hell hFail
    by_contra hNoFailure
    have hshort {y c d : X} (J : Hinge y c d)
        (hNear : c ∈ Metric.ball p ell ∨ d ∈ Metric.ball p ell)
        (hLength : J.totalLength < 2 * ell / 3) : J.SatisfiesComparison := by
      by_contra hBad
      have hJFail := (Hinge.failsComparison_iff_not J).mpr hBad
      apply hNoFailure
      rcases hNear with hc | hd
      · exact ⟨c, hc, y, c, d, J, Or.inl rfl, hLength, hJFail⟩
      · exact ⟨d, hd, y, c, d, J, Or.inr rfl, hLength, hJFail⟩
    obtain ⟨y, c, d, J, hEndpoint, hLength, hJFail⟩ := hFail
    exact ((Hinge.failsComparison_iff_not J).mp hJFail)
      (HingeExtension.extension hgeo hlocal p ell hell hshort J hEndpoint hLength)

/-- Local nonnegative lower curvature comparison globalizes in every complete
geodesic metric space. -/
theorem cbb_of_locallyCBB {X : Type u} [MetricSpace X] [CompleteSpace X]
    (hgeo : Geodesic X) (hlocal : LocallyCBB 0 X) : CBB 0 X := by
  intro p x y z _ _ _ _ hxy hyz hzx
  obtain ⟨px⟩ := hgeo p x
  obtain ⟨py⟩ := hgeo p y
  obtain ⟨pz⟩ := hgeo p z
  let gx := GermRepresentative.toGerm ⟨x, hxy.2.1, px⟩
  let gy := GermRepresentative.toGerm ⟨y, hyz.2.1, py⟩
  let gz := GermRepresentative.toGerm ⟨z, hzx.2.1, pz⟩
  let Hxy : Hinge p x y := ⟨px, py⟩
  let Hyz : Hinge p y z := ⟨py, pz⟩
  let Hzx : Hinge p z x := ⟨pz, px⟩
  have hxy_le : KModels.comparisonAngle 0 (dist p x) (dist p y) (dist x y) ≤
      germAngle 0 gx gy :=
    (ShortHinges.comparison_iff_angle_le hlocal Hxy hxy.2.1 hyz.2.1).mp
      (hingeComparison_of_locallyCBB hgeo hlocal p x y Hxy)
  have hyz_le : KModels.comparisonAngle 0 (dist p y) (dist p z) (dist y z) ≤
      germAngle 0 gy gz :=
    (ShortHinges.comparison_iff_angle_le hlocal Hyz hyz.2.1 hzx.2.1).mp
      (hingeComparison_of_locallyCBB hgeo hlocal p y z Hyz)
  have hzx_le : KModels.comparisonAngle 0 (dist p z) (dist p x) (dist z x) ≤
      germAngle 0 gz gx :=
    (ShortHinges.comparison_iff_angle_le hlocal Hzx hzx.2.1 hxy.2.1).mp
      (hingeComparison_of_locallyCBB hgeo hlocal p z x Hzx)
  obtain ⟨U, hU, hcomp⟩ := hlocal p
  exact (add_le_add (add_le_add hxy_le hyz_le) hzx_le).trans
    (AngleSum.angleSum hU hcomp gx gy gz)

end Geo05
