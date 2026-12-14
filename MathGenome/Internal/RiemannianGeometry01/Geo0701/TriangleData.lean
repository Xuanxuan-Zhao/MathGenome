import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.TriangleData

set_option autoImplicit false

noncomputable section

namespace Geo0701.TriangleData
open SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.MetricData P202.ConnectionData P202.GeodesicData P202.CurveData
open P202.CompleteExponentialData P202.Geometry
open Set

universe u v

abbrev Side := @Specs.Geo0701.TriangleData.Side
abbrev Triangle := @Specs.Geo0701.TriangleData.Triangle
variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M} {g : RiemannianMetric S}
  {C : Connection (tangentBundle S)} {p q : M}

abbrev Side.length (s : Side g C p q) := Specs.Geo0701.TriangleData.Side.length s
abbrev Side.point (s : Side g C p q) := Specs.Geo0701.TriangleData.Side.point s
abbrev Side.initialVelocity (s : Side g C p q) :=
  Specs.Geo0701.TriangleData.Side.initialVelocity s
abbrev Side.reversedPhase (s : Side g C p q) :=
  Specs.Geo0701.TriangleData.Side.reversedPhase s
abbrev Side.reverse (s : Side g C p q) := Specs.Geo0701.TriangleData.Side.reverse s
abbrev Triangle.perimeter (T : Triangle g C) := Specs.Geo0701.TriangleData.Triangle.perimeter T
abbrev includedAngle := @Specs.Geo0701.TriangleData.includedAngle
abbrev Matches := @Specs.Geo0701.TriangleData.Matches.{u, v}
abbrev CorrespondingPoints := @Specs.Geo0701.TriangleData.CorrespondingPoints.{u, v}

@[simp] theorem Side.point_start (s : Side g C p q) : s.point 0 = p :=
  s.start_eq

@[simp] theorem Side.point_end (s : Side g C p q) : s.point s.length = q :=
  s.end_eq

@[simp] theorem Side.reverse_point (s : Side g C p q) (t : ℝ) :
    s.reverse.point t = s.point (s.length - t) := by
  change s.point ((-1 : ℝ) * t + s.length) = s.point (s.length - t)
  rw [neg_one_mul, sub_eq_add_neg, add_comm]

theorem Side.initialVelocity_unit (s : Side g C p q) (hs : 0 < s.length) :
    tangentNorm g p s.initialVelocity = 1 := by
  have hcast (x y : M) (h : x = y) (w : TangentSpace S x) :
      tangentNorm g y (h ▸ w) = tangentNorm g x w := by
    subst y
    rfl
  exact (hcast _ _ s.start_eq (s.phase 0).2).trans
    (s.unit_speed hs 0 ⟨le_rfl, hs.le⟩)

theorem includedAngle_mem :
    Specs.Geo0701.TriangleData.angleRangeType.{u} := by
  intro n M _ S g C p q r s t hs ht
  exact ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩

/-- The canonical P202 length integral on a closed subinterval of a side. -/
private theorem subinterval_length (s : Side g C p q) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ s.length) :
    ∃ γ : PiecewiseC1Curve S a b, EqOn γ s.point (Icc a b) ∧
      P202.CurveData.length g γ = b - a := by
  have hsub : Icc a b ⊆ Icc 0 s.length := Icc_subset_Icc ha hb
  let γ := CompleteExponentialMinimizers.geodesicRepresentative
    C s.domain s.phase s.geodesic hab (hsub.trans s.segment_subset)
  have htrace : EqOn γ s.point (Icc a b) := fun _ _ => rfl
  refine ⟨γ, htrace, ?_⟩
  rcases hab.lt_or_eq with hlt | rfl
  · have hL : 0 < s.length := ha.trans_lt (hlt.trans_le hb)
    have hu := s.unit_speed hL a ⟨ha, hab.trans hb⟩
    change (∫ t in a..b, speed g γ t) = b - a
    rw [GeodesicCriticalityCorners.geodesic_piece_length_of_eqOn g C s.leviCivita
      s.domain s.phase s.geodesic hlt (hsub.trans s.segment_subset) γ htrace, hu, one_mul]
  · simp [P202.CurveData.length]

theorem Side.realizesLength :
    Specs.Geo0701.TriangleData.realizesLengthType.{u} := by
  intro n M _ _ S g C p q s
  obtain ⟨γ, htrace, hlength⟩ := subinterval_length s (a := 0) (b := s.length) le_rfl
    (CompleteExponentialMinimizers.lengthDistance_nonneg g p q) le_rfl
  exact ⟨γ, htrace, hlength.trans (sub_zero s.length)⟩

private theorem distance_le_subinterval (s : Side g C p q) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ s.length) :
    lengthDistance g (s.point a) (s.point b) ≤ b - a := by
  obtain ⟨γ, htrace, hlength⟩ := subinterval_length s ha hab hb
  simpa only [htrace (show a ∈ Icc a b from ⟨le_rfl, hab⟩),
    htrace (show b ∈ Icc a b from ⟨hab, le_rfl⟩), hlength] using
    CompleteExponentialMinimizers.lengthDistance_le_length g γ

theorem Side.distanceAlong :
    Specs.Geo0701.TriangleData.distanceAlongType.{u} := by
  intro n M _ _ S g C p q s a b ha hab hb
  refine le_antisymm (distance_le_subinterval s ha hab hb) ?_
  have hleft : lengthDistance g p (s.point a) ≤ a := by
    simpa only [Side.point_start, sub_zero] using
      distance_le_subinterval s le_rfl ha (hab.trans hb)
  have hright : lengthDistance g (s.point b) q ≤ s.length - b := by
    simpa only [Side.point_end] using distance_le_subinterval s (ha.trans hab) hb le_rfl
  have htotal : s.length ≤ lengthDistance g p (s.point a) +
      (lengthDistance g (s.point a) (s.point b) + lengthDistance g (s.point b) q) :=
    (CompleteExponentialMinimizers.lengthDistance_triangle g p (s.point a) q).trans
      (add_le_add le_rfl
        (CompleteExponentialMinimizers.lengthDistance_triangle g (s.point a) (s.point b) q))
  linarith

end Geo0701.TriangleData
