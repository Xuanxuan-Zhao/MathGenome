import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.HProductLimits
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.HRayClasses
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.HTripodFibers
import Batteries.Tactic.OpenPrivate

/-! Equal-time comparison and independence of ray representatives in D01.04. -/

open Metric
open scoped ENNReal

namespace Geo05

open SegmentSpec (ArcInterval)
open private ray_dist_start from MathGenome.Internal.MetricAndCoarseGeometry.Geo05.HProductLimits

universe u

variable {X : Type u} [MetricSpace X] {o x y : X} {τ : ℝ}

/-- Restrict a ray to the arclength interval ending at its time-`s` point. -/
private def truncateRay (a : GeodesicRay o) (s : Set.Ici (0 : ℝ)) :
    UnitSegment o (a.val s) := by
  refine ⟨fun t => a.val ⟨t.val, t.property.1⟩, ?_, ?_, ?_⟩
  · apply Isometry.of_dist_eq
    intro t u
    exact a.property.1.dist_eq _ _
  · exact a.property.2
  · exact congrArg a.val (Subtype.ext (ray_dist_start a s))

theorem segments_close_of_le_product {τ : ℝ} (hG : Geodesic X)
    (hτ : UniformTripodFiberBound X τ) {o x y : X}
    (a : UnitSegment o x) (b : UnitSegment o y) (t : Set.Ici (0 : ℝ))
    (h : (t : ℝ) ≤ gromovProduct o x y) :
    ∃ (s : ArcInterval o x) (r : ArcInterval o y),
      (s : ℝ) = t.val ∧ (r : ℝ) = t.val ∧ dist (a.val s) (b.val r) ≤ τ := by
  let s : ArcInterval o x := ⟨t.val, t.property, h.trans (gromovProduct_le_dist_left o x y)⟩
  let r : ArcInterval o y := ⟨t.val, t.property, h.trans (gromovProduct_le_dist_right o x y)⟩
  exact ⟨s, r, rfl, rfl, ((uniformTripodFiberBound_iff hG τ).1 hτ).2 o x y a b s r rfl h⟩

private theorem exists_sample_product_gt (p q : PointOrRay o) {t : ℝ} (ht : 0 ≤ t)
    (h : ENNReal.ofReal t < extendedGromovProduct o p q) :
    ∃ s r : Set.Ici (0 : ℝ), t < gromovProduct o (p.sample s) (q.sample r) := by
  change ENNReal.ofReal t <
    ⨆ s : Set.Ici (0 : ℝ), ⨆ r : Set.Ici (0 : ℝ),
      ENNReal.ofReal (gromovProduct o (p.sample s) (q.sample r)) at h
  obtain ⟨s, hs⟩ := lt_iSup_iff.mp h
  obtain ⟨r, hr⟩ := lt_iSup_iff.mp hs
  exact ⟨s, r, (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht).mp hr⟩

theorem segment_ray_close_of_lt_product {τ : ℝ} (hG : Geodesic X)
    (hτ : UniformTripodFiberBound X τ) {o x : X}
    (a : UnitSegment o x) (b : GeodesicRay o) (t : Set.Ici (0 : ℝ))
    (h : ENNReal.ofReal (t : ℝ) < extendedGromovProduct o (Sum.inl x) (Sum.inr b)) :
    ∃ s : ArcInterval o x, (s : ℝ) = t.val ∧ dist (a.val s) (b.val t) ≤ τ := by
  obtain ⟨_, u, hu⟩ := exists_sample_product_gt (Sum.inl x) (Sum.inr b) t.property h
  change (t : ℝ) < gromovProduct o x (b.val u) at hu
  obtain ⟨s, r, hs, hr, hd⟩ :=
    segments_close_of_le_product hG hτ a (truncateRay b u) t hu.le
  have he : (truncateRay b u).val r = b.val t := congrArg b.val (Subtype.ext hr)
  exact ⟨s, hs, he ▸ hd⟩

theorem rays_close_of_lt_product {τ : ℝ} (hG : Geodesic X) (hτ : UniformTripodFiberBound X τ) {o : X}
    (a b : GeodesicRay o) (t : Set.Ici (0 : ℝ))
    (h : ENNReal.ofReal (t : ℝ) < extendedGromovProduct o (Sum.inr a) (Sum.inr b)) :
    dist (a.val t) (b.val t) ≤ τ := by
  obtain ⟨u, v, huv⟩ := exists_sample_product_gt (Sum.inr a) (Sum.inr b) t.property h
  change (t : ℝ) < gromovProduct o (a.val u) (b.val v) at huv
  obtain ⟨s, r, hs, hr, hd⟩ :=
    segments_close_of_le_product hG hτ (truncateRay a u) (truncateRay b v) t huv.le
  have he₁ : (truncateRay a u).val s = a.val t := congrArg a.val (Subtype.ext hs)
  have he₂ : (truncateRay b v).val r = b.val t := congrArg b.val (Subtype.ext hr)
  simpa only [he₁, he₂] using hd

private theorem rayAsymptotic_of_equalTime_dist_le {a b : GeodesicRay o} {R : ℝ}
    (hR : 0 ≤ R) (h : ∀ t, dist (a.val t) (b.val t) ≤ R) : RayAsymptotic a b :=
  (rayAsymptotic_iff_bounded a b).2
    ⟨R, hR, fun t => ⟨t, h t⟩, fun t => ⟨t, by rw [dist_comm]; exact h t⟩⟩

private theorem rayProduct_eq_top_of_rayAsymptotic {a b : GeodesicRay o}
    (h : RayAsymptotic a b) :
    extendedGromovProduct o (Sum.inr a) (Sum.inr b) = ⊤ := by
  obtain ⟨R, hR, hab, _⟩ := (rayAsymptotic_iff_bounded a b).1 h
  have hdist (t : Set.Ici (0 : ℝ)) : dist (a.val t) (b.val t) ≤ 2 * R := by
    obtain ⟨s, hs⟩ := hab t
    have htime := abs_dist_sub_le (b.val s) (a.val t) o
    rw [dist_comm (b.val s) o, dist_comm (a.val t) o,
      ray_dist_start, ray_dist_start, dist_comm (b.val s) (a.val t)] at htime
    have hbt : dist (b.val s) (b.val t) ≤ R := by
      rw [b.property.1.dist_eq]
      exact htime.trans hs
    linarith [dist_triangle (a.val t) (b.val s) (b.val t)]
  apply ENNReal.eq_top_of_forall_nnreal_le
  intro r
  let t : Set.Ici (0 : ℝ) := ⟨(r : ℝ) + R, add_nonneg r.coe_nonneg hR⟩
  have hrt : (r : ℝ) ≤ gromovProduct o (a.val t) (b.val t) := by
    rw [gromovProduct_eq, ray_dist_start, ray_dist_start]
    change (r : ℝ) ≤ ((r : ℝ) + R + ((r : ℝ) + R) - dist (a.val t) (b.val t)) / 2
    linarith [hdist t]
  rw [ENNReal.coe_nnreal_eq]
  exact (ENNReal.ofReal_le_ofReal hrt).trans
    (sampleGromovProduct_le_extended o (Sum.inr a) (Sum.inr b) t t)

theorem rayProduct_eq_top_iff_rayAsymptotic {τ : ℝ} (hG : Geodesic X)
    (hτ : UniformTripodFiberBound X τ) {o : X}
    (a b : GeodesicRay o) :
    extendedGromovProduct o (Sum.inr a) (Sum.inr b) = ⊤ ↔ RayAsymptotic a b := by
  refine ⟨fun h => rayAsymptotic_of_equalTime_dist_le hτ.1 ?_, rayProduct_eq_top_of_rayAsymptotic⟩
  intro t
  exact rays_close_of_lt_product hG hτ a b t (h.symm ▸ ENNReal.ofReal_lt_top)

theorem rayAsymptotic_iff_equalTime_dist_le {τ : ℝ} (hG : Geodesic X)
    (hτ : UniformTripodFiberBound X τ) {o : X}
    (a b : GeodesicRay o) :
    RayAsymptotic a b ↔ ∀ t : Set.Ici (0 : ℝ), dist (a.val t) (b.val t) ≤ τ := by
  refine ⟨fun h t => rays_close_of_lt_product hG hτ a b t ?_,
    rayAsymptotic_of_equalTime_dist_le hτ.1⟩
  rw [rayProduct_eq_top_of_rayAsymptotic h]
  exact ENNReal.ofReal_lt_top

private theorem extendedGromovProduct_le_of_equalTime_dist_le {a b : GeodesicRay o}
    (hτ : 0 ≤ τ) (h : ∀ t, dist (a.val t) (b.val t) ≤ τ) (p : PointOrRay o) :
    extendedGromovProduct o (Sum.inr a) p ≤
      extendedGromovProduct o (Sum.inr b) p + ENNReal.ofReal τ := by
  refine iSup₂_le fun s t => ?_
  have hreal : gromovProduct o (a.val s) (p.sample t) ≤
      gromovProduct o (b.val s) (p.sample t) + τ := by
    simp only [gromovProduct_eq, ray_dist_start]
    linarith [h s, dist_triangle_left (b.val s) (p.sample t) (a.val s)]
  change ENNReal.ofReal (gromovProduct o (a.val s) (p.sample t)) ≤ _
  calc
    _ ≤ ENNReal.ofReal (gromovProduct o (b.val s) (p.sample t) + τ) :=
      ENNReal.ofReal_le_ofReal hreal
    _ = ENNReal.ofReal (gromovProduct o (b.val s) (p.sample t)) + ENNReal.ofReal τ :=
      ENNReal.ofReal_add (gromovProduct_nonneg _ _ _) hτ
    _ ≤ _ := add_le_add (sampleGromovProduct_le_extended o (Sum.inr b) p s t) le_rfl

theorem extendedGromovProduct_ray_replacement {τ : ℝ} (hG : Geodesic X)
    (hτ : UniformTripodFiberBound X τ) {o : X} {a b : GeodesicRay o}
    (h : RayAsymptotic a b) (p : PointOrRay o) :
    extendedGromovProduct o (Sum.inr a) p ≤
      extendedGromovProduct o (Sum.inr b) p + ENNReal.ofReal τ ∧
    extendedGromovProduct o (Sum.inr b) p ≤
      extendedGromovProduct o (Sum.inr a) p + ENNReal.ofReal τ := by
  have hab := (rayAsymptotic_iff_equalTime_dist_le hG hτ a b).mp h
  exact ⟨extendedGromovProduct_le_of_equalTime_dist_le hτ.1 hab p,
    extendedGromovProduct_le_of_equalTime_dist_le hτ.1
      (fun t => by rw [dist_comm]; exact hab t) p⟩

private theorem extendedGromovProduct_le_of_replacement (hG : Geodesic X)
    (hτ : UniformTripodFiberBound X τ) {p p' : PointOrRay o}
    (h : Sum.LiftRel Eq RayAsymptotic p p') (q : PointOrRay o) :
    extendedGromovProduct o p q ≤ extendedGromovProduct o p' q + ENNReal.ofReal τ := by
  cases h with
  | inl h => exact h ▸ le_self_add
  | inr h => exact (extendedGromovProduct_ray_replacement hG hτ h q).1

theorem extendedProductsDiverge_congr {τ : ℝ} (hG : Geodesic X)
    (hτ : UniformTripodFiberBound X τ) {o : X}
    (a a' b b' : ℕ → PointOrRay o)
    (ha : ∀ n, Sum.LiftRel Eq RayAsymptotic (a n) (a' n))
    (hb : ∀ n, Sum.LiftRel Eq RayAsymptotic (b n) (b' n)) :
    let diverges (p q : ℕ → PointOrRay o) :=
      ∀ R : ℝ≥0∞, R < ⊤ → ∃ N : ℕ, ∀ n m : ℕ, N ≤ n → N ≤ m →
        R < extendedGromovProduct o (p n) (q m)
    diverges a b ↔ diverges a' b' := by
  let C := ENNReal.ofReal τ
  have hC : C < ⊤ := ENNReal.ofReal_lt_top
  have transfer (p p' q q' : ℕ → PointOrRay o)
      (hp : ∀ n, Sum.LiftRel Eq RayAsymptotic (p n) (p' n))
      (hq : ∀ m, Sum.LiftRel Eq RayAsymptotic (q m) (q' m))
      (h : ∀ R : ℝ≥0∞, R < ⊤ → ∃ N : ℕ, ∀ n m : ℕ, N ≤ n → N ≤ m →
        R < extendedGromovProduct o (p n) (q m))
      (R : ℝ≥0∞) (hR : R < ⊤) :
      ∃ N : ℕ, ∀ n m : ℕ, N ≤ n → N ≤ m →
        R < extendedGromovProduct o (p' n) (q' m) := by
    obtain ⟨N, hN⟩ := h (R + C + C) (ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨hR, hC⟩, hC⟩)
    refine ⟨N, fun n m hn hm => lt_of_not_ge fun hbound => ?_⟩
    have hleft := extendedGromovProduct_le_of_replacement hG hτ (hp n) (q m)
    have hright := extendedGromovProduct_le_of_replacement hG hτ (hq m) (p' n)
    rw [extendedGromovProduct_comm o (q m), extendedGromovProduct_comm o (q' m)] at hright
    exact (hN n m hn hm).not_ge
      (hleft.trans (add_le_add (hright.trans (add_le_add hbound le_rfl)) le_rfl))
  have reverseRel {p q : PointOrRay o} (h : Sum.LiftRel Eq RayAsymptotic p q) :
      Sum.LiftRel Eq RayAsymptotic q p := by
    cases h with
    | inl h => exact Sum.LiftRel.inl h.symm
    | inr h => exact Sum.LiftRel.inr ((rayAsymptotic_equivalence o).symm h)
  exact ⟨transfer a a' b b' ha hb,
    transfer a' a b' b (fun n => reverseRel (ha n)) (fun m => reverseRel (hb m))⟩

end Geo05
