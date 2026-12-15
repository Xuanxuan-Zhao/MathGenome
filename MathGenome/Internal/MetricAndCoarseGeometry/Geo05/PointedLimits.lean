import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.Pointed
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.ProperGeodesic
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.GeodesicLength
import Mathlib.Tactic.Linarith

/-! Stability of length and geodesicity under pointed convergence (C02.03). -/

open scoped NNReal

namespace Geo05

universe u v

/-- Pull back the endpoints and map their approximate midpoint into the limit. -/
theorem approximateMidpointOfPointedApproximation
    {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
    {o : X} {p : Y} {R : ℝ} {δ : ℝ≥0} {f : Metric.closedBall o R → Y}
    (hX : LengthSpace X) (hf : IsPointedApproximation o p R δ f)
    (x y : Y) (r : ℝ) (hx : dist x p ≤ r) (hy : dist y p ≤ r)
    (hR : 3 * r + 3 < R) (hδ : (δ : ℝ) < 1 / 4) :
    ∃ a b m : Metric.closedBall o R,
      dist (f a) x ≤ (δ : ℝ) ∧ dist (f b) y ≤ (δ : ℝ) ∧
      dist (a : X) o ≤ r + 2 * (δ : ℝ) ∧
      dist (b : X) o ≤ r + 2 * (δ : ℝ) ∧
      dist a b ≤ dist x y + 3 * (δ : ℝ) ∧
      dist (m : X) o < R ∧ IsMidpoint a b m (δ : ℝ) ∧
      IsMidpoint x y (f m) (9 * (δ : ℝ) / 2) := by
  have hr : 0 ≤ r := dist_nonneg.trans hx
  have hinner : r ≤ R - (δ : ℝ) := by linarith
  have hdense := isDenseWithin_range_iff.mp hf.denseWithin
  obtain ⟨a, ha⟩ := hdense x (Metric.mem_closedBall.mpr (hx.trans hinner))
  obtain ⟨b, hb⟩ := hdense y (Metric.mem_closedBall.mpr (hy.trans hinner))
  let base : Metric.closedBall o R := ⟨o, Metric.mem_closedBall_self hf.radius_pos.le⟩
  have hbase : f base = p := hf.map_basepoint
  have hdis := distortion_le_iff.mp hf.distortion_le
  have radius (c : Metric.closedBall o R) (z : Y) (hz : dist z p ≤ r)
      (hc : dist (f c) z ≤ (δ : ℝ)) : dist (c : X) o ≤ r + 2 * (δ : ℝ) := by
    have h := (abs_le.mp (hdis c base)).1
    rw [hbase, Subtype.dist_eq] at h
    change -(δ : ℝ) ≤ dist (f c) p - dist (c : X) o at h
    linarith [dist_triangle (f c) z p]
  have har := radius a x hx ha
  have hbr := radius b y hy hb
  have hab : dist a b ≤ dist x y + 3 * (δ : ℝ) := by
    have h := (abs_le.mp (hdis a b)).1
    linarith [dist_triangle4 (f a) x y (f b), (dist_comm y (f b)).trans_le hb]
  have hxy : dist x y ≤ 2 * r := by
    linarith [dist_triangle x p y, (dist_comm p y).trans_le hy]
  have hδpos : 0 < (δ : ℝ) := hf.error_pos
  obtain ⟨z, hzδ, haz, hzb⟩ := hasApproximateMidpoints_of_lengthSpace hX
    (a : X) (b : X) (δ : ℝ) hδpos
  have hzr : dist z o < R := by
    rw [Subtype.dist_eq] at hab
    linarith [dist_triangle z (a : X) o, dist_comm z (a : X)]
  let m : Metric.closedBall o R := ⟨z, Metric.mem_closedBall.mpr hzr.le⟩
  have ham : dist a m ≤ dist a b / 2 + (δ : ℝ) := haz
  have hmb : dist m b ≤ dist a b / 2 + (δ : ℝ) := hzb
  refine ⟨a, b, m, ha, hb, har, hbr, hab, hzr, ⟨hzδ, ham, hmb⟩,
    ⟨by positivity, ?_, ?_⟩⟩
  · linarith [dist_triangle x (f a) (f m), (dist_comm x (f a)).trans_le ha,
      (abs_le.mp (hdis a m)).2]
  · linarith [dist_triangle (f m) (f b) y, (abs_le.mp (hdis m b)).2]

section
variable {X : ℕ → Type u} {Y : Type v} [∀ i, MetricSpace (X i)] [MetricSpace Y]
variable {o : ∀ i, X i} {p : Y}

/-- A complete pointed limit of length spaces is a length space. -/
theorem lengthSpaceOfPointedApproxConverges [CompleteSpace Y]
    (hX : ∀ i, LengthSpace (X i)) (hconv : PointedApproxConverges X Y o p) :
    LengthSpace Y := by
  apply lengthSpace_iff_hasApproximateMidpoints.mpr
  intro x y ε hε
  let r := max (dist x p) (dist y p)
  have hr : 0 ≤ r := dist_nonneg.trans (le_max_left _ _)
  let R := 3 * r + 4
  have hR : 0 < R := by dsimp [R]; linarith
  let δ : ℝ≥0 := ⟨min (ε / 5) (1 / 8), by positivity⟩
  have hδ : 0 < δ := by
    change 0 < min (ε / 5) (1 / 8)
    exact lt_min (by linarith) (by norm_num)
  have hsmall : (δ : ℝ) < 1 / 4 :=
    (min_le_right _ _).trans_lt (by norm_num)
  have hδR : (δ : ℝ) < R := by dsimp [R]; linarith
  obtain ⟨i, f, hf⟩ := (hconv R hR δ hδ hδR).exists
  obtain ⟨a, b, m, _, _, _, _, _, _, _, hm⟩ :=
    approximateMidpointOfPointedApproximation (hX i) hf x y r
      (le_max_left _ _) (le_max_right _ _) (by dsimp [R]; linarith) hsmall
  have hδε : 9 * (δ : ℝ) / 2 ≤ ε := by
    have hδle : (δ : ℝ) ≤ ε / 5 := min_le_left _ _
    linarith
  exact ⟨f m, hε.le, hm.2.1.trans (add_le_add le_rfl hδε),
    hm.2.2.trans (add_le_add le_rfl hδε)⟩

/-- Properness of the limit upgrades the length assertion to geodesicity. -/
theorem geodesicOfProperPointedLimitOfLengthSpaces [ProperSpace Y]
    (hX : ∀ i, LengthSpace (X i)) (hconv : PointedApproxConverges X Y o p) :
    Geodesic Y :=
  geodesic_of_proper_lengthSpace (lengthSpaceOfPointedApproxConverges hX hconv)

/-- In particular, a proper limit of pointed proper geodesic spaces is geodesic. -/
theorem geodesicOfProperPointedLimitOfProperGeodesicSpaces
    [∀ i, ProperSpace (X i)] [ProperSpace Y]
    (hX : ∀ i, Geodesic (X i)) (hconv : PointedApproxConverges X Y o p) :
    Geodesic Y :=
  geodesicOfProperPointedLimitOfLengthSpaces (fun i => lengthSpace_of_geodesic (hX i)) hconv

end

end Geo05
