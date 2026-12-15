import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KGerms
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KProjection
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KProjectionAngle

/-! Transfer the normalized Alexandrov angle limit to the joint arclength filter. -/

set_option autoImplicit false

open Filter Set
open scoped Topology

namespace Geo05.KProjectionAngle

open LinearAlgebraicGroups.Geometry
  (CAT0 comparisonAngle segmentComparisonAngle alexandrovAngle)

universe u

variable {X : Type u} [MetricSpace X] {p : X}

/-- The fraction corresponding to an admissible positive arclength.
The value outside the segment's positive arclength interval is immaterial. -/
private noncomputable def arclengthFraction (L : ℝ) (hL : 0 < L) (s : ℝ) : Ioc (0 : ℝ) 1 :=
  if hs : s ∈ Ioc 0 L then ⟨s / L, div_pos hs.1 hL, (div_le_one hL).2 hs.2⟩
  else ⟨1, zero_lt_one, le_rfl⟩

private theorem tendsto_arclengthFractions {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    Tendsto (fun st : ℝ × ℝ => (arclengthFraction A hA st.1, arclengthFraction B hB st.2))
      positiveArclengthPairs atBot := by
  refine tendsto_atBot.2 fun z => ?_
  have hrect : Ioc 0 ((z.1 : ℝ) * A) ×ˢ Ioc 0 ((z.2 : ℝ) * B) ∈
      positiveArclengthPairs :=
    prod_mem_prod (Ioc_mem_nhdsGT (mul_pos z.1.property.1 hA))
      (Ioc_mem_nhdsGT (mul_pos z.2.property.1 hB))
  filter_upwards [hrect] with st hst
  have hs : st.1 ∈ Ioc 0 A :=
    ⟨hst.1.1, hst.1.2.trans (mul_le_of_le_one_left hA.le z.1.property.2)⟩
  have ht : st.2 ∈ Ioc 0 B :=
    ⟨hst.2.1, hst.2.2.trans (mul_le_of_le_one_left hB.le z.2.property.2)⟩
  change (arclengthFraction A hA st.1 : ℝ) ≤ z.1.val ∧
    (arclengthFraction B hB st.2 : ℝ) ≤ z.2.val
  exact ⟨by simpa only [arclengthFraction, dite_eq_left hs] using (div_le_iff₀ hA).2 hst.1.2,
    by simpa only [arclengthFraction, dite_eq_left ht] using (div_le_iff₀ hB).2 hst.2.2⟩

private theorem normalize_at_arclength (a : GermRepresentative p) {s : ℝ}
    (hs : s ∈ Ioc 0 a.length) :
    let t := arclengthFraction a.length a.length_pos s
    (UnitSegment.normalize a.segment).val ⟨t.val, t.property.1.le, t.property.2⟩ =
      a.point s := by
  change a.segment.val _ = a.point s
  rw [GermRepresentative.point, GermSpec.GermRepresentative.point,
    dite_eq_left (show s ∈ Icc 0 a.length from ⟨hs.1.le, hs.2⟩)]
  apply congrArg a.segment.val
  apply Subtype.ext
  change (arclengthFraction a.length a.length_pos s : ℝ) * a.length = s
  simp only [arclengthFraction, dite_eq_left hs]
  exact div_mul_cancel₀ _ a.length_pos.ne'

private theorem hasHingeAngle_normalize (hX : CAT0 X) (a b : GermRepresentative p) :
    HasHingeAngle 0 a b
      (alexandrovAngle (UnitSegment.normalize a.segment) (UnitSegment.normalize b.segment)) := by
  have h := (hX.tendsto_segmentComparisonAngle (dist_pos.mp a.length_pos)
    (dist_pos.mp b.length_pos) (UnitSegment.normalize a.segment)
    (UnitSegment.normalize b.segment)).comp (tendsto_arclengthFractions a.length_pos b.length_pos)
  apply h.congr'
  filter_upwards [eventually_admissible_hingeComparisonAngle 0 a b] with st hst
  obtain ⟨hs, ht, _⟩ := hst
  dsimp only [Function.comp_apply, segmentComparisonAngle]
  have ha := normalize_at_arclength a hs
  have hb := normalize_at_arclength b ht
  dsimp only at ha hb
  erw [ha, hb]
  unfold comparisonAngle GermSpec.hingeComparisonAngle
    Specs.Geo05.KModels.comparisonAngleValue Specs.Geo05.KModels.angleCosineValue
  rw [ite_eq_left rfl, dist_comm p (a.point st.1), dist_comm p (b.point st.2),
    a.dist_point_base ⟨hs.1.le, hs.2⟩, b.dist_point_base ⟨ht.1.le, ht.2⟩]

/-- The joint arclength limit equals MathGenome's Alexandrov angle. -/
theorem hasGermAngle_alexandrovAngle (hX : CAT 0 X) (a b : GermRepresentative p)
    (α : GeodesicSegment p a.endpoint) (β : GeodesicSegment p b.endpoint) :
    HasGermAngle 0 a.toGerm b.toGerm (alexandrovAngle α β) ∧
      germAngle 0 a.toGerm b.toGerm = alexandrovAngle α β := by
  have hcat := (KFlatBridge.cat0_iff X).2 ⟨⟨p⟩, hX⟩
  rw [(hcat.uniquelyGeodesic.2 p a.endpoint).elim α (UnitSegment.normalize a.segment),
    (hcat.uniquelyGeodesic.2 p b.endpoint).elim β (UnitSegment.normalize b.segment)]
  have h := (hasGermAngle_toGerm_iff 0 a b _).2 (hasHingeAngle_normalize hcat a b)
  exact ⟨h, germAngle_eq h⟩

/-- Both germs can be sampled independently at positive arclengths tending to zero. -/
theorem exists_germAngle (hX : CAT 0 X) (g h : GeodesicGerm p) :
    ∃ θ : ℝ, HasGermAngle 0 g h θ := by
  refine Quotient.inductionOn₂ g h ?_
  intro a b
  exact ⟨_, (hasGermAngle_alexandrovAngle hX a b
    (UnitSegment.normalize a.segment) (UnitSegment.normalize b.segment)).1⟩

/-- Convex projection makes at least a right angle at the projected point. -/
theorem pi_div_two_le_germAngle_nearestPoint {C : Set X} (hX : CAT 0 X)
    [CompleteSpace C] (hne : C.Nonempty) (hC : GeodesicConvex C) (x : X) {q : X}
    (hq : q ∈ C) :
    let p := KProjection.nearestPoint C x
    ∀ (hx : x ≠ p) (hpq : q ≠ p) (a : UnitSegment p x) (b : UnitSegment p q),
      Real.pi / 2 ≤ germAngle 0
        (GermRepresentative.toGerm ⟨x, dist_pos.mpr hx.symm, a⟩)
        (GermRepresentative.toGerm ⟨q, dist_pos.mpr hpq.symm, b⟩) := by
  intro p hx hpq a b
  let g : GermRepresentative p := ⟨x, dist_pos.mpr hx.symm, a⟩
  let h : GermRepresentative p := ⟨q, dist_pos.mpr hpq.symm, b⟩
  change Real.pi / 2 ≤ germAngle 0 g.toGerm h.toGerm
  rw [(hasGermAngle_alexandrovAngle hX g h
    (UnitSegment.normalize a) (UnitSegment.normalize b)).2]
  have hcat := (KFlatBridge.cat0_iff X).2 ⟨⟨p⟩, hX⟩
  exact hcat.pi_div_two_le_alexandrovAngle_of_isNearestPoint hC
    (KProjection.isNearestPoint_nearestPoint hX hne hC x) hq hx.symm hpq.symm _ _

end Geo05.KProjectionAngle
