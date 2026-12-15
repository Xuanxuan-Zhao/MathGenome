import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KShortHinges
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KSupplement
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KHingeStep

set_option autoImplicit false

open Set
open Geo05.SegmentSpec (ArcInterval arcStart arcEnd)

namespace Geo05.HingeStep

universe u

variable {X : Type u} [MetricSpace X]

private def reparametrize {x y c d : X} (seg : UnitSegment x y)
    (f : ArcInterval c d → ArcInterval x y) (hf : Isometry f)
    (hstart : seg.val (f (arcStart c d)) = c)
    (hend : seg.val (f (arcEnd c d)) = d) : UnitSegment c d :=
  ⟨seg.val ∘ f, seg.property.1.comp hf, hstart, hend⟩

private theorem point_at_end {x : X} (g : GermRepresentative x) :
    g.point g.length = g.endpoint := by
  unfold GermRepresentative.point GermSpec.GermRepresentative.point
  rw [dite_eq_left (show g.length ∈ Icc 0 g.length from ⟨g.length_pos.le, le_rfl⟩)]
  exact g.segment.property.2.2

private theorem prediction_sq (hX : LocallyCBB 0 X) {x a b : X} (H : Hinge x a b)
    (ha : 0 < dist x a) (hb : 0 < dist x b) :
    H.prediction ^ 2 = dist x a ^ 2 + dist x b ^ 2 -
      2 * dist x a * dist x b * Real.cos
        (germAngle 0 (GermRepresentative.toGerm ⟨a, ha, H.left⟩)
          (GermRepresentative.toGerm ⟨b, hb, H.right⟩)) := by
  rw [H.prediction_of_angle ha hb (LowerAngles.jointLimitOfLocallyCBB hX x _ _).1]
  exact KChord.chord_sq _ _ _ ha.le hb.le

private theorem upper_bound {s t h u cosθ : ℝ}
    (hh : 0 < h) (ht : 0 ≤ t)
    (hu : u ^ 2 ≤ s ^ 2 + h ^ 2 - 2 * s * h * cosθ) :
    u ^ 2 + (t - h) ^ 2 + (t - h) * (h ^ 2 + u ^ 2 - s ^ 2) / h ≤
      s ^ 2 + t ^ 2 - 2 * s * t * cosθ := by
  apply le_of_mul_le_mul_left _ hh
  calc
    h * (u ^ 2 + (t - h) ^ 2 + (t - h) * (h ^ 2 + u ^ 2 - s ^ 2) / h) =
        t * u ^ 2 + h * (t - h) ^ 2 + (t - h) * (h ^ 2 - s ^ 2) := by
      field_simp [hh.ne']
      ring
    _ ≤ t * (s ^ 2 + h ^ 2 - 2 * s * h * cosθ) +
        h * (t - h) ^ 2 + (t - h) * (h ^ 2 - s ^ 2) := by
      exact add_le_add_left (add_le_add_left (mul_le_mul_of_nonneg_left hu ht) _) _
    _ = h * (s ^ 2 + t ^ 2 - 2 * s * t * cosθ) := by ring

private theorem next_prediction_sq (hX : LocallyCBB 0 X)
    {x y a b : X} (join : UnitSegment y a) (backward : UnitSegment y x)
    (forward : UnitSegment y b)
    (hx : 0 < dist y x) (hb : 0 < dist y b)
    (hadd : dist x b = dist y x + dist y b)
    (hshort : PredictionSpec.SatisfiesComparison ⟨join, backward⟩) :
    PredictionSpec.prediction ⟨join, forward⟩ ^ 2 ≤
      dist y a ^ 2 + dist y b ^ 2 +
        dist y b * (dist y x ^ 2 + dist y a ^ 2 - dist x a ^ 2) / dist y x := by
  let Hback : Hinge y a x := ⟨join, backward⟩
  let Hnext : Hinge y a b := ⟨join, forward⟩
  by_cases ha : 0 < dist y a
  · let A : GermRepresentative y := ⟨a, ha, join⟩
    let B : GermRepresentative y := ⟨x, hx, backward⟩
    let F : GermRepresentative y := ⟨b, hb, forward⟩
    let β := germAngle 0 A.toGerm B.toGerm
    let φ := germAngle 0 A.toGerm F.toGerm
    obtain ⟨U, hU, hcomp⟩ := hX y
    have hsupp := (KSupplement.supplementaryOfDistAdd hU hcomp B F
      (r := B.length) (s := F.length) ⟨hx, le_rfl⟩ ⟨hb, le_rfl⟩
      (by rw [point_at_end, point_at_end]; exact hadd)).2 A.toGerm
    have angle_comm (G : GermRepresentative y) :
        germAngle 0 G.toGerm A.toGerm = germAngle 0 A.toGerm G.toGerm :=
      germAngle_eq (KAngleTriangle.hasGermAngle_comm.mp
        (LowerAngles.jointLimitOfLocallyCBB hX y A.toGerm G.toGerm).1)
    rw [angle_comm B, angle_comm F] at hsupp
    change β + φ = Real.pi at hsupp
    have hcos : Real.cos φ = - Real.cos β := by
      rw [show φ = Real.pi - β by linarith, Real.cos_pi_sub]
    have hsquare : dist a x ^ 2 ≤ Hback.prediction ^ 2 :=
      (sq_le_sq₀ dist_nonneg Hback.prediction_nonneg).2 hshort
    rw [prediction_sq hX Hback ha hx] at hsquare
    rw [dist_comm a x] at hsquare
    change dist x a ^ 2 ≤ dist y a ^ 2 + dist y x ^ 2 -
      2 * dist y a * dist y x * Real.cos β at hsquare
    have hcos_bound : 2 * dist y a * dist y x * Real.cos β ≤
        dist y x ^ 2 + dist y a ^ 2 - dist x a ^ 2 := by linarith
    have hforward : 2 * dist y a * dist y b * Real.cos β ≤
        dist y b * (dist y x ^ 2 + dist y a ^ 2 - dist x a ^ 2) / dist y x := by
      apply (le_div_iff₀ hx).2
      calc
        (2 * dist y a * dist y b * Real.cos β) * dist y x =
            dist y b * (2 * dist y a * dist y x * Real.cos β) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hcos_bound hb.le
    change Hnext.prediction ^ 2 ≤ _
    rw [prediction_sq hX Hnext ha hb]
    change dist y a ^ 2 + dist y b ^ 2 - 2 * dist y a * dist y b * Real.cos φ ≤ _
    rw [hcos]
    linarith only [hforward]
  · have ha0 : dist y a = 0 := le_antisymm (le_of_not_gt ha) dist_nonneg
    change Hnext.prediction ^ 2 ≤ _
    rw [Hnext.prediction_eq_dist_of_zero_leg (Or.inl ha0)]
    obtain rfl := dist_eq_zero.mp ha0
    simp [dist_comm x y]

theorem step : HingeStepSpec.step.{u} := by
  intro X _ hgeo hX p ell hell hshort x a b H hendpoint hs ht hst hlong hlen hfail
  change Hinge x a b at H
  let s := dist x a
  let t := dist x b
  let h := (2 * ell / 3 - s) / 3
  change 2 * ell / 3 ≤ s + t at hlong
  change s + t < ell at hlen
  have hlow : ell / 18 < h := by dsimp [h]; linarith
  have hhigh : h ≤ 2 * ell / 9 := by dsimp [h]; linarith
  have hh : h ∈ Ioo 0 t := ⟨by linarith, by linarith⟩
  refine ⟨hh, ?_⟩
  let i : ArcInterval x b := ⟨h, hh.1.le, hh.2.le⟩
  let y := H.right.val i
  let u := dist y a
  have hxy : dist x y = h := by
    calc
      dist x y = dist (H.right.val (arcStart x b)) (H.right.val i) :=
        congrArg (fun q => dist q y) H.right.property.2.1.symm
      _ = dist (arcStart x b) i := H.right.property.1.dist_eq _ _
      _ = h := by
        change dist (0 : ℝ) h = h
        rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos hh.1]
  have hyx : dist y x = h := (dist_comm y x).trans hxy
  have hyb : dist y b = t - h := by
    calc
      dist y b = dist (H.right.val i) (H.right.val (arcEnd x b)) :=
        congrArg (dist y) H.right.property.2.2.symm
      _ = dist i (arcEnd x b) := H.right.property.1.dist_eq _ _
      _ = t - h := by
        change dist h t = t - h
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hh.2)]
        ring
  have hanear : a ∈ Metric.ball p ell := by
    apply Metric.mem_ball.mpr
    rcases hendpoint with rfl | rfl
    · simpa using hell
    · exact (dist_triangle a x b).trans_lt (by simpa [dist_comm a x, s, t] using hlen)
  have hs₁ : s + h < 2 * ell / 3 := by dsimp [h]; linarith
  have hs₂ : s + 2 * h < 2 * ell / 3 := by dsimp [h]; linarith
  have hu : u ≤ s + h := by
    dsimp [u, s]
    linarith only [dist_triangle y x a, hyx]
  let initialMap (r : ArcInterval x y) : ArcInterval x b :=
    ⟨r.val, r.property.1, r.property.2.trans (hxy.trans_le hh.2.le)⟩
  let backwardMap (r : ArcInterval y x) : ArcInterval x b :=
    ⟨h - r.val, sub_nonneg.mpr (r.property.2.trans_eq hyx),
      (sub_le_self _ r.property.1).trans hh.2.le⟩
  let forwardMap (r : ArcInterval y b) : ArcInterval x b :=
    ⟨h + r.val, add_nonneg hh.1.le r.property.1, by
      have hr := r.property.2
      change r.val ≤ dist y b at hr
      linarith only [hr, hyb]⟩
  let initial : UnitSegment x y := reparametrize H.right initialMap
    (Isometry.of_dist_eq fun r v => rfl) H.right.property.2.1 (by
      change H.right.val (initialMap (arcEnd x y)) = H.right.val i
      exact congrArg H.right.val (Subtype.ext hxy))
  let backward : UnitSegment y x := reparametrize H.right backwardMap
    (Isometry.of_dist_eq fun r v => by
      change |(h - r.val) - (h - v.val)| = |r.val - v.val|
      rw [show (h - r.val) - (h - v.val) = -(r.val - v.val) by ring, abs_neg])
    (by change H.right.val (backwardMap (arcStart y x)) = H.right.val i
        exact congrArg H.right.val (Subtype.ext (sub_zero h)))
    (by
      refine (congrArg H.right.val (Subtype.ext ?_)).trans H.right.property.2.1
      change h - dist y x = 0
      linarith)
  let forward : UnitSegment y b := reparametrize H.right forwardMap
    (Isometry.of_dist_eq fun r v => by
      change |(h + r.val) - (h + v.val)| = |r.val - v.val|
      rw [show (h + r.val) - (h + v.val) = r.val - v.val by ring])
    (by change H.right.val (forwardMap (arcStart y b)) = H.right.val i
        exact congrArg H.right.val (Subtype.ext (add_zero h)))
    (by
      refine (congrArg H.right.val (Subtype.ext ?_)).trans H.right.property.2.2
      change h + dist y b = t
      linarith)
  let Hin : Hinge x a y := ⟨H.left, initial⟩
  have hin : Hin.SatisfiesComparison :=
    hshort Hin (Or.inl hanear) (show s + dist x y < _ by rwa [hxy])
  have hy : 0 < dist x y := hxy ▸ hh.1
  let I : GermRepresentative x := ⟨y, hy, initial⟩
  let B : GermRepresentative x := ⟨b, ht, H.right⟩
  let A : GermRepresentative x := ⟨a, hs, H.left⟩
  let θ := germAngle 0 A.toGerm B.toGerm
  have hgerm : I.toGerm = B.toGerm := by
    apply (GermRepresentative.toGerm_eq_iff I B).2
    refine ⟨h, hh.1, hxy.ge, hh.2.le, ?_⟩
    intro r hr
    have hI : r ∈ Icc 0 I.length := ⟨hr.1, hr.2.trans hxy.ge⟩
    have hB : r ∈ Icc 0 B.length := ⟨hr.1, hr.2.trans hh.2.le⟩
    unfold GermSpec.GermRepresentative.point
    rw [dite_eq_left hI, dite_eq_left hB]
    rfl
  have hfirst : u ^ 2 ≤ s ^ 2 + h ^ 2 - 2 * s * h * Real.cos θ := by
    have bound : dist a y ^ 2 ≤ Hin.prediction ^ 2 :=
      (sq_le_sq₀ dist_nonneg Hin.prediction_nonneg).2 hin
    rw [prediction_sq hX Hin hs hy, dist_comm a y] at bound
    change u ^ 2 ≤ s ^ 2 + dist x y ^ 2 -
      2 * s * dist x y * Real.cos (germAngle 0 A.toGerm I.toGerm) at bound
    rwa [hgerm, hxy] at bound
  have hbound : u ^ 2 + (t - h) ^ 2 + (t - h) * (h ^ 2 + u ^ 2 - s ^ 2) / h ≤
      H.prediction ^ 2 := by
    rw [prediction_sq hX H hs ht]
    exact upper_bound hh.1 ht.le hfirst
  refine ⟨hlow, hhigh, hxy, hyb, hanear, hs₁, (show u + h ≤ s + 2 * h by linarith only [hu]), hs₂, initial, backward, forward,
    fun r => ⟨(initialMap r).property, rfl⟩,
    fun r => ⟨(backwardMap r).property, rfl⟩,
    fun r => ⟨(forwardMap r).property, rfl⟩, hin, hfirst, hgeo y a, ?_⟩
  intro join
  let Hback : Hinge y a x := ⟨join, backward⟩
  let Hnext : Hinge y a b := ⟨join, forward⟩
  have hback : Hback.SatisfiesComparison :=
    hshort Hback (Or.inl hanear) (show u + dist y x < _ by linarith)
  have hnext : Hnext.prediction ^ 2 ≤
      u ^ 2 + (t - h) ^ 2 + (t - h) * (h ^ 2 + u ^ 2 - s ^ 2) / h := by
    have bound := next_prediction_sq hX join backward forward
      (hyx ▸ hh.1) (hyb ▸ sub_pos.mpr hh.2)
      (show t = dist y x + dist y b by linarith) hback
    rwa [hyx, hyb] at bound
  have hpred : Hnext.prediction ≤ H.prediction :=
    (sq_le_sq₀ Hnext.prediction_nonneg H.prediction_nonneg).1 (hnext.trans hbound)
  refine ⟨hback, hnext, hbound, hpred, lt_of_le_of_lt hpred hfail, ?_⟩
  change u + dist y b ≤ s + t
  linarith only [hu, hyb]

end Geo05.HingeStep
