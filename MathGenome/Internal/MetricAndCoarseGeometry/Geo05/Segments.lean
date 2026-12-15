import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Segments

/-! Unit-speed and normalized segments, with their arclength reparametrization. -/

open Set unitInterval

namespace Geo05

universe u

noncomputable section

variable {X : Type u} [MetricSpace X]

abbrev GeodesicSegment (x y : X) := SegmentSpec.GeodesicSegment x y
abbrev GeodesicConvex (C : Set X) := SegmentSpec.GeodesicConvex C
abbrev UnitSegment (x y : X) := SegmentSpec.UnitSegment x y
abbrev GeodesicRay (o : X) := SegmentSpec.GeodesicRay o
abbrev GeodesicLine (X : Type u) [MetricSpace X] := SegmentSpec.GeodesicLine X
abbrev Geodesic (X : Type u) [MetricSpace X] := SegmentSpec.Geodesic X
abbrev GeodesicTriangle (X : Type u) [MetricSpace X] := SegmentSpec.GeodesicTriangle X

abbrev GeodesicTriangle.perimeter (T : GeodesicTriangle X) := SegmentSpec.GeodesicTriangle.perimeter T

abbrev segmentMetric (x y : X) : MetricSpace (GeodesicSegment x y) :=
  SegmentSpec.segmentMetric x y

open SegmentSpec (ArcInterval arcStart arcEnd arcParameter)

private theorem arcParameter_zero (x y : X) : arcParameter x y 0 = arcStart x y := by
  apply Subtype.ext
  change (0 : ℝ) * dist x y = 0
  exact zero_mul _

private theorem arcParameter_one (x y : X) : arcParameter x y 1 = arcEnd x y := by
  apply Subtype.ext
  change (1 : ℝ) * dist x y = dist x y
  exact one_mul _

private theorem dist_arcParameter (x y : X) (s t : I) :
    dist (arcParameter x y s) (arcParameter x y t) = dist s t * dist x y := by
  change |(s : ℝ) * dist x y - (t : ℝ) * dist x y| = |(s : ℝ) - (t : ℝ)| * dist x y
  rw [← sub_mul, abs_mul, abs_of_nonneg dist_nonneg]

/-- Normalize an isometric segment to the unit interval. -/
def UnitSegment.normalize {x y : X} (p : UnitSegment x y) : GeodesicSegment x y := by
  let f : I → X := p.val ∘ arcParameter x y
  have hc : Continuous f := p.property.1.continuous.comp
    ((continuous_subtype_val.mul continuous_const).subtype_mk _)
  have hs : f 0 = x := by
    change p.val (arcParameter x y 0) = x
    rw [arcParameter_zero]
    exact p.property.2.1
  have ht : f 1 = y := by
    change p.val (arcParameter x y 1) = y
    rw [arcParameter_one]
    exact p.property.2.2
  refine ⟨⟨⟨f, hc⟩, hs, ht⟩, fun s t => ?_⟩
  change dist (p.val (arcParameter x y s)) (p.val (arcParameter x y t)) = _
  rw [p.property.1.dist_eq, dist_arcParameter]

private def unitParameter {x y : X} (r : ArcInterval x y) : I :=
  ⟨(r : ℝ) / dist x y, div_nonneg r.property.1 dist_nonneg, by
    by_cases h : dist x y = 0
    · simp [h]
    exact (div_le_one (lt_of_le_of_ne dist_nonneg (Ne.symm h))).2 r.property.2⟩

private theorem arcParameter_unitParameter {x y : X} (r : ArcInterval x y) :
    arcParameter x y (unitParameter r) = r := by
  apply Subtype.ext
  change (r : ℝ) / dist x y * dist x y = (r : ℝ)
  by_cases h : dist x y = 0
  · have hr : (r : ℝ) = 0 := le_antisymm (h ▸ r.property.2) r.property.1
    simp [hr]
  exact div_mul_cancel₀ _ h

private theorem unitParameter_arcParameter {x y : X} (h : dist x y ≠ 0) (t : I) :
    unitParameter (arcParameter x y t) = t := by
  apply Subtype.ext
  exact mul_div_cancel_right₀ (t : ℝ) h

/-- Parametrize a normalized geodesic by arclength. -/
def GeodesicSegment.toUnitSegment {x y : X} (p : GeodesicSegment x y) : UnitSegment x y := by
  refine ⟨fun r => p.val (unitParameter r), ?_, ?_, ?_⟩
  · apply isometry_iff_dist_eq.mpr
    intro r s
    rw [p.property, ← dist_arcParameter x y, arcParameter_unitParameter,
      arcParameter_unitParameter]
  · change p.val (unitParameter (arcStart x y)) = x
    have h : unitParameter (arcStart x y) = 0 := Subtype.ext (zero_div _)
    rw [h, p.val.source]
  · change p.val (unitParameter (arcEnd x y)) = y
    by_cases h : dist x y = 0
    · have hxy : x = y := dist_eq_zero.mp h
      have hp : p.val (unitParameter (arcEnd x y)) = p.val 0 := by
        apply dist_eq_zero.mp
        rw [p.property, h, mul_zero]
      rw [hp, p.val.source, hxy]
    · rw [← arcParameter_one, unitParameter_arcParameter h, p.val.target]

/-- The arclength and constant-speed presentations agree, even for a constant segment. -/
def UnitSegment.equivGeodesicSegment (x y : X) : UnitSegment x y ≃ GeodesicSegment x y where
  toFun := UnitSegment.normalize
  invFun := GeodesicSegment.toUnitSegment
  left_inv p := by
    apply Subtype.ext
    funext r
    change p.val (arcParameter x y (unitParameter r)) = p.val r
    rw [arcParameter_unitParameter]
  right_inv p := by
    apply Subtype.ext
    apply Path.ext
    funext t
    change p.val (unitParameter (arcParameter x y t)) = p.val t
    by_cases h : dist x y = 0
    · apply dist_eq_zero.mp
      rw [p.property, h, mul_zero]
    · rw [unitParameter_arcParameter h]

theorem segment_equiv :
    ∀ x y : X, ∃ e : UnitSegment x y ≃ GeodesicSegment x y,
      ∀ (p : UnitSegment x y) (t : I), (e p).val t = p.val (arcParameter x y t) :=
  fun x y => ⟨UnitSegment.equivGeodesicSegment x y, fun _ _ => rfl⟩

theorem geodesic_iff_normalized :
    Geodesic X ↔ ∀ x y : X, Nonempty (GeodesicSegment x y) := by
  constructor
  · intro h x y
    exact (h x y).map (UnitSegment.equivGeodesicSegment x y)
  · intro h x y
    exact (h x y).map (UnitSegment.equivGeodesicSegment x y).symm

theorem segment_dist_le_iff (x y : X) (p q : GeodesicSegment x y) (r : ℝ) :
    dist p q ≤ r ↔ ∀ t : I, dist (p.val t) (q.val t) ≤ r :=
  ContinuousMap.dist_le_iff_of_nonempty

end

end Geo05
