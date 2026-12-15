import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KAngleTriangle
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KLowerAngles
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KDirections

set_option autoImplicit false

noncomputable section

namespace Geo05.Directions

open UniformSpace

universe u

variable {X : Type u} [MetricSpace X] {p : X} {k : ℝ}

abbrev AngleMetricExists (k : ℝ) (p : X) := DirectionSpec.AngleMetricExists k p

abbrev anglePseudoMetric (h : AngleMetricExists k p) := DirectionSpec.anglePseudoMetric h

abbrev AngleQuotient (h : AngleMetricExists k p) := DirectionSpec.AngleQuotient h

abbrev SpaceOfDirections (h : AngleMetricExists k p) := DirectionSpec.SpaceOfDirections h

abbrev toDirection (h : AngleMetricExists k p) := DirectionSpec.toDirection h

theorem angleMetricOfLocallyCBB (_hGeo : Geodesic X) (hCBB : LocallyCBB k X) (p : X) :
    AngleMetricExists k p :=
  KAngleTriangle.angle_pseudoMetric k fun g h =>
    ⟨germAngle k g h, (LowerAngles.jointLimitOfLocallyCBB hCBB p g h).1⟩

theorem anglePseudoMetric_dist (h : AngleMetricExists k p) (g g' : GeodesicGerm p) :
    @dist _ (anglePseudoMetric h).toDist g g' = germAngle k g g' ∧
      @dist _ (anglePseudoMetric h).toDist g g' ∈ Set.Icc 0 Real.pi :=
  Classical.choose_spec h g g'

theorem angleQuotient_eq_iff (h : AngleMetricExists k p) (g g' : GeodesicGerm p) :
    letI := anglePseudoMetric h
    (SeparationQuotient.mk g : AngleQuotient h) = SeparationQuotient.mk g' ↔
      germAngle k g g' = 0 := by
  let := anglePseudoMetric h
  rw [← dist_eq_zero, SeparationQuotient.dist_mk, (anglePseudoMetric_dist h g g').1]

theorem toDirection_dist (h : AngleMetricExists k p) (g g' : GeodesicGerm p) :
    dist (toDirection h g) (toDirection h g') = germAngle k g g' := by
  let := anglePseudoMetric h
  change dist ((SeparationQuotient.mk g : AngleQuotient h) : Completion (AngleQuotient h))
    ((SeparationQuotient.mk g' : AngleQuotient h) : Completion (AngleQuotient h)) = _
  rw [Completion.dist_eq, SeparationQuotient.dist_mk, (anglePseudoMetric_dist h g g').1]

theorem toDirection_eq_iff (h : AngleMetricExists k p) (g g' : GeodesicGerm p) :
    toDirection h g = toDirection h g' ↔ germAngle k g g' = 0 := by
  rw [← dist_eq_zero, toDirection_dist]

theorem denseRange_toDirection (h : AngleMetricExists k p) : DenseRange (toDirection h) := by
  let := anglePseudoMetric h
  change DenseRange (((↑) : AngleQuotient h → Completion (AngleQuotient h)) ∘
    SeparationQuotient.mk)
  exact Completion.denseRange_coe.comp SeparationQuotient.surjective_mk.denseRange
    (Completion.continuous_coe (AngleQuotient h))

theorem directions_dist_mem (h : AngleMetricExists k p) (ξ η : SpaceOfDirections h) :
    dist ξ η ∈ Set.Icc 0 Real.pi := by
  refine ⟨dist_nonneg, ?_⟩
  refine isClosed_property2 (p := fun x y => dist x y ≤ Real.pi)
    (denseRange_toDirection h) (isClosed_le continuous_dist continuous_const) ?_ ξ η
  intro g g'
  rw [toDirection_dist, ← (anglePseudoMetric_dist h g g').1]
  exact (anglePseudoMetric_dist h g g').2.2

theorem directions_complete (h : AngleMetricExists k p) : CompleteSpace (SpaceOfDirections h) := by
  let := anglePseudoMetric h
  exact inferInstanceAs (CompleteSpace (Completion (AngleQuotient h)))

theorem directions_isEmpty (h : AngleMetricExists k p) (hempty : IsEmpty (GeodesicGerm p)) :
    IsEmpty (SpaceOfDirections h) :=
  ⟨fun ξ => (denseRange_toDirection h).nonempty_iff.mpr ⟨ξ⟩ |>.elim hempty.false⟩

end Geo05.Directions
