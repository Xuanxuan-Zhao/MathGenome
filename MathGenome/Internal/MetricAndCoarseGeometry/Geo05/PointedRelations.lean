import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.Pointed
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.Relations
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.PointedRelations
import Mathlib.Tactic.Linarith

open scoped ENNReal NNReal

namespace Geo05

universe u v

abbrev IsPointedBallRelation : Specs.Geo05.IsPointedBallRelationType.{u, v} :=
  @Specs.Geo05.IsPointedBallRelation

private theorem exists_relation_of_approximation {X : Type u} {Y : Type v}
    [MetricSpace X] [MetricSpace Y] {o : X} {p : Y} {R : ℝ} {ε δ : ℝ≥0}
    (hR : 0 < R) (hδ₁ : (δ : ℝ) ≤ 1) (hδε : 3 * (δ : ℝ) ≤ (ε : ℝ))
    {f : Metric.closedBall o (R + 1) → Y}
    (hf : IsPointedApproximation o p (R + 1) δ f) :
    ∃ S : Set (X × Y), IsPointedBallRelation o p R ε S := by
  let base : Metric.closedBall o (R + 1) :=
    ⟨o, Metric.mem_closedBall_self hf.radius_pos.le⟩
  have hδ₀ : 0 ≤ (δ : ℝ) := δ.coe_nonneg
  have hdist := distortion_le_iff.mp hf.distortion_le
  have hrad (a : Metric.closedBall o (R + 1)) :
      |dist (f a) p - dist (a : X) o| ≤ (δ : ℝ) := by
    have h := hdist a base
    rw [show f base = p from hf.map_basepoint] at h
    exact h
  let S : Set (X × Y) := {q | ∃ a : Metric.closedBall o (R + 1), (a : X) = q.1 ∧
    (a : X) ∈ Metric.closedBall o R ∧ q.2 ∈ Metric.closedBall p R ∧
    dist (f a) q.2 ≤ (δ : ℝ)}
  refine ⟨S, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨x, y⟩ ⟨a, rfl, ha, hy, _⟩
    exact ⟨ha, hy⟩
  · refine ⟨base, rfl, Metric.mem_closedBall_self hR.le, Metric.mem_closedBall_self hR.le, ?_⟩
    rw [show f base = p from hf.map_basepoint, dist_self]
    exact hδ₀
  · change relationDistortion S ≤ (ε : ℝ≥0∞)
    rw [← ENNReal.ofReal_coe_nnreal]
    apply (relationDistortion_le_ofReal_iff ε.coe_nonneg).mpr
    rintro ⟨x, y⟩ ⟨a, rfl, _, _, hay⟩ ⟨x', y'⟩ ⟨b, rfl, _, _, hby⟩
    have hab := hdist a b
    change |dist (f a) (f b) - dist (a : X) (b : X)| ≤ (δ : ℝ) at hab
    have hyy := dist_dist_dist_le (f a) (f b) y y'
    rw [Real.dist_eq] at hyy
    change |dist (a : X) (b : X) - dist y y'| ≤ (ε : ℝ)
    obtain ⟨hab₁, hab₂⟩ := abs_le.mp hab
    obtain ⟨hyy₁, hyy₂⟩ := abs_le.mp hyy
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro x hx
    have hx' := Metric.mem_closedBall.mp hx
    let a : Metric.closedBall o (R + 1) := ⟨x, Metric.mem_closedBall.mpr (by
      linarith [ε.coe_nonneg])⟩
    have ha := (abs_le.mp (hrad a)).2
    change dist (f a) p - dist x o ≤ (δ : ℝ) at ha
    exact ⟨f a, a, rfl, Metric.mem_closedBall.mpr (by linarith [ε.coe_nonneg]),
      Metric.mem_closedBall.mpr (by linarith), by simpa only [dist_self] using hδ₀⟩
  · intro y hy
    have hy' := Metric.mem_closedBall.mp hy
    have hlarge : y ∈ Metric.closedBall p (R + 1 - (δ : ℝ)) :=
      Metric.mem_closedBall.mpr (by linarith only [hy', hδ₁, ε.coe_nonneg])
    obtain ⟨a, ha⟩ := isDenseWithin_range_iff.mp hf.denseWithin y hlarge
    have htriangle := dist_triangle (f a) y p
    have hradial := (abs_le.mp (hrad a)).1
    exact ⟨a, a, rfl, Metric.mem_closedBall.mpr (by linarith),
      Metric.mem_closedBall.mpr (by linarith [ε.coe_nonneg]), ha⟩

private theorem exists_approximation_of_relation {X : Type u} {Y : Type v}
    [MetricSpace X] [MetricSpace Y] {o : X} {p : Y} {R : ℝ} {ε δ : ℝ≥0}
    (hR : 0 < R) (hε : 0 < ε) (hεR : (ε : ℝ) < R)
    (hδ₁ : (δ : ℝ) ≤ 1) (hδε : (δ : ℝ) ≤ (ε : ℝ))
    {S : Set (X × Y)} (hS : IsPointedBallRelation o p (R + 1) δ S) :
    ∃ f : Metric.closedBall o R → Y, IsPointedApproximation o p R ε f := by
  classical
  have hselect (a : Metric.closedBall o R) :
      ∃ y, ((a : X), y) ∈ S ∧ ((a : X) = o → y = p) := by
    by_cases ha : (a : X) = o
    · exact ⟨p, by simpa only [ha] using hS.mem_basepoints, fun _ => rfl⟩
    · have haR := Metric.mem_closedBall.mp a.property
      obtain ⟨y, hy⟩ := hS.covers_left a (Metric.mem_closedBall.mpr (by linarith))
      exact ⟨y, hy, fun h => (ha h).elim⟩
  choose f hf hfbase using hselect
  have hbound : relationDistortion S ≤ (δ : ℝ≥0∞) := hS.distortion_le
  rw [← ENNReal.ofReal_coe_nnreal] at hbound
  have hdist := (relationDistortion_le_ofReal_iff δ.coe_nonneg).mp hbound
  refine ⟨f, hR, hε, hεR, hfbase _ rfl, ?_, ?_⟩
  · apply distortion_le_iff.mpr
    intro a b
    have hab : |dist (a : X) (b : X) - dist (f a) (f b)| ≤ (δ : ℝ) :=
      hdist _ (hf a) _ (hf b)
    rw [abs_sub_comm]
    exact hab.trans hδε
  · apply isDenseWithin_range_iff.mpr
    intro y hy
    have hy' := Metric.mem_closedBall.mp hy
    obtain ⟨x, hx⟩ := hS.covers_right y (Metric.mem_closedBall.mpr (by linarith))
    have hrad : |dist x o - dist y p| ≤ (δ : ℝ) :=
      hdist _ hx _ hS.mem_basepoints
    have hxR : x ∈ Metric.closedBall o R :=
      Metric.mem_closedBall.mpr (by linarith [(abs_le.mp hrad).2])
    let a : Metric.closedBall o R := ⟨x, hxR⟩
    have hclose : |dist x x - dist (f a) y| ≤ (δ : ℝ) := hdist _ (hf a) _ hx
    exact ⟨a, by simpa only [dist_self, zero_sub, abs_neg, abs_of_nonneg dist_nonneg]
      using hclose.trans hδε⟩

/-- The local approximation criterion is equivalent to relations with both inner balls covered. -/
theorem pointedApproxConverges_iff_relations
    {X : ℕ → Type u} {Y : Type v} [∀ i, MetricSpace (X i)] [MetricSpace Y]
    [∀ i, ProperSpace (X i)] [ProperSpace Y] (o : ∀ i, X i) (p : Y) :
    PointedApproxConverges X Y o p ↔
      ∀ R : ℝ, 0 < R → ∀ ε : ℝ≥0, 0 < ε → (ε : ℝ) < R →
        ∀ᶠ i in Filter.atTop, ∃ S : Set (X i × Y), IsPointedBallRelation (o i) p R ε S := by
  constructor <;> intro h R hR ε hε hεR
  all_goals
    have hε' : 0 < (ε : ℝ) := NNReal.coe_pos.mpr hε
    let δ : ℝ≥0 := ⟨min (1 / 2) ((ε : ℝ) / 4), le_min (by norm_num) (by linarith)⟩
    have hδ : 0 < δ := NNReal.coe_pos.mp (lt_min (by norm_num) (by linarith))
    have hδ₁ : (δ : ℝ) ≤ 1 / 2 := min_le_left _ _
    have hδε : (δ : ℝ) ≤ (ε : ℝ) / 4 := min_le_right _ _
    have hlarge : (δ : ℝ) < R + 1 := by linarith
    filter_upwards [h (R + 1) (by linarith) δ hδ hlarge] with i hi
  · obtain ⟨f, hf⟩ := hi
    exact exists_relation_of_approximation hR (by linarith) (by linarith) hf
  · obtain ⟨S, hS⟩ := hi
    exact exists_approximation_of_relation hR hε hεR (by linarith) (by linarith) hS

end Geo05
