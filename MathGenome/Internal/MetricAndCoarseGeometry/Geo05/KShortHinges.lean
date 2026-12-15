import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KPrediction
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KLowerAngles
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KShortHinges

set_option autoImplicit false

open Set
open scoped ENNReal

namespace Geo05.ShortHinges

universe u

variable {X : Type u} [MetricSpace X] {x p q : X}

private theorem angleDefined (hp : 0 < dist x p) (hq : 0 < dist x q) :
    KModels.AngleDefined 0 (dist x p) (dist x q) (dist p q) := by
  refine ⟨(KModels.admissibleLengths_iff _ _ _ _).2 ?_, hp, hq⟩
  refine ⟨hp.le, hq.le, dist_nonneg, ?_, dist_triangle x p q, ?_, ?_⟩
  · simpa only [dist_comm q p] using dist_triangle x q p
  · simpa only [dist_comm p x, dist_comm q x] using dist_triangle_right p q x
  · have hD : KModels.D 0 = ⊤ := by
      change (if (0 : ℝ) > 0 then _ else _) = _
      simp
    simp [hD]

theorem comparison_iff_angle_le (hX : LocallyCBB 0 X) (h : Hinge x p q)
    (hp : 0 < dist x p) (hq : 0 < dist x q) :
    h.SatisfiesComparison ↔
      KModels.comparisonAngle 0 (dist x p) (dist x q) (dist p q) ≤
        germAngle 0 (GermRepresentative.toGerm ⟨p, hp, h.left⟩)
          (GermRepresentative.toGerm ⟨q, hq, h.right⟩) := by
  obtain ⟨hangle, hmem⟩ := LowerAngles.jointLimitOfLocallyCBB hX x
    (GermRepresentative.toGerm ⟨p, hp, h.left⟩)
    (GermRepresentative.toGerm ⟨q, hq, h.right⟩)
  have hdef := angleDefined hp hq
  obtain ⟨hpD, hqD, _⟩ := KAngles.sidesLtD hdef.1
  change dist p q ≤ h.prediction ↔ _
  rw [h.prediction_of_angle hp hq hangle]
  change dist p q ≤ KModels.oppositeLength 0 (dist x p) (dist x q) _ ↔ _
  conv_lhs => rw [← KAngles.oppositeLengthComparisonAngle hdef]
  exact (KAngles.oppositeLengthStrictMono hp hq hpD hqD).le_iff_le
    (KAngles.comparisonAngleMem hdef) hmem

private theorem point_length (a : GermRepresentative x) :
    a.point a.length = a.endpoint := by
  unfold GermRepresentative.point GermSpec.GermRepresentative.point
  rw [dite_eq_left (show a.length ∈ Icc 0 a.length from ⟨a.length_pos.le, le_rfl⟩)]
  exact a.segment.property.2.2

theorem exists_radius (hX : LocallyCBB 0 X) (o : X) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ {x p q : X} (h : Hinge x p q),
        (p ∈ Metric.ball o ε ∨ q ∈ Metric.ball o ε) →
        h.totalLength < ε → h.SatisfiesComparison := by
  obtain ⟨U, hU, hcomp⟩ := hX o
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨R / 3, by positivity, ?_⟩
  intro x p q h hnear hlen
  by_cases hp : 0 < dist x p
  · by_cases hq : 0 < dist x q
    · change dist x p + dist x q < R / 3 at hlen
      have hcenter : dist x o < 2 * (R / 3) := by
        rcases hnear with hpnear | hqnear
        · have htri := dist_triangle x p o
          linarith [Metric.mem_ball.mp hpnear, hq.le]
        · have htri := dist_triangle x q o
          linarith [Metric.mem_ball.mp hqnear, hp.le]
      have hstay (a : GermRepresentative x) (hlen' : a.length < R / 3) :
          HingeMono.staysThrough U a a.length := by
        refine ⟨⟨a.length_pos, le_rfl⟩, ?_⟩
        intro s hs
        apply hball
        rw [Metric.mem_ball]
        have htri := dist_triangle (a.point s) x o
        rw [a.dist_point_base ⟨hs.1, hs.2⟩] at htri
        linarith [hs.2]
      let a : GermRepresentative x := ⟨p, hp, h.left⟩
      let b : GermRepresentative x := ⟨q, hq, h.right⟩
      have ha : a.length < R / 3 := by
        change dist x p < R / 3
        linarith [hq.le]
      have hb : b.length < R / 3 := by
        change dist x q < R / 3
        linarith [hp.le]
      have hap : a.point a.length = p := point_length a
      have hbq : b.point b.length = q := point_length b
      have hdef : KModels.AngleDefined 0 a.length b.length
          (dist (a.point a.length) (b.point b.length)) := by
        rw [hap, hbq]
        exact angleDefined hp hq
      have hle := (LowerAngles.jointLimitOn hcomp a b (hstay a ha) (hstay b hb) hdef).2.2.2
      apply (comparison_iff_angle_le hX h hp hq).2
      change KModels.comparisonAngle 0 a.length b.length (dist p q) ≤
        germAngle 0 a.toGerm b.toGerm
      change KModels.comparisonAngle 0 a.length b.length
        (dist (a.point a.length) (b.point b.length)) ≤ germAngle 0 a.toGerm b.toGerm at hle
      simpa only [hap, hbq] using hle
    · exact (h.prediction_eq_dist_of_zero_leg (Or.inr (le_antisymm (le_of_not_gt hq)
        dist_nonneg))).ge
  · exact (h.prediction_eq_dist_of_zero_leg (Or.inl (le_antisymm (le_of_not_gt hp)
      dist_nonneg))).ge

end Geo05.ShortHinges
