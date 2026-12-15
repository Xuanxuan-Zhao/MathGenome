import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.CrossMetric
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.PointedRelations
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.PointedPairs
import Mathlib.Data.Nat.Find

open Filter Topology
open scoped ENNReal NNReal

namespace Geo05

universe u v

private noncomputable def pairError (k : ℕ) : ℝ≥0 := 1 / ((k : ℝ≥0) + 1)

private theorem pairError_pos (k : ℕ) : 0 < pairError k := by
  unfold pairError
  positivity

private theorem pairError_le_one (k : ℕ) : (pairError k : ℝ) ≤ 1 := by
  change ((1 / ((k : ℝ≥0) + 1) : ℝ≥0) : ℝ) ≤ 1
  push_cast
  exact (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])

private theorem pairError_antitone : Antitone (fun k => (pairError k : ℝ)) := by
  intro j k hjk
  change ((1 / ((k : ℝ≥0) + 1) : ℝ≥0) : ℝ) ≤
    ((1 / ((j : ℝ≥0) + 1) : ℝ≥0) : ℝ)
  push_cast
  have hjk' : (j : ℝ) ≤ k := by exact_mod_cast hjk
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

private theorem pairError_eventually_lt {level : ℕ → ℕ}
    (hlevel : Tendsto level atTop atTop) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i in atTop, (pairError (level i) : ℝ) < δ := by
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
  have hk' : (pairError k : ℝ) < δ := by
    simpa [pairError] using hk
  exact (hlevel.eventually (eventually_ge_atTop k)).mono fun i hi =>
    (pairError_antitone hi).trans_lt hk'

/-- At level zero the inner radius is zero, so the origins alone suffice. -/
private theorem singleton_pointed_relation {X : Type u} {Y : Type v}
    [MetricSpace X] [MetricSpace Y] (o : X) (p : Y) :
    IsPointedBallRelation o p 1 (pairError 0) ({(o, p)} : Set (X × Y)) := by
  have hzero : pairError 0 = 1 := by simp [pairError]
  rw [hzero]
  refine ⟨?_, Set.mem_singleton _, ?_, ?_, ?_⟩
  · intro z hz
    rw [Set.mem_singleton_iff.mp hz]
    exact ⟨Metric.mem_closedBall_self zero_le_one, Metric.mem_closedBall_self zero_le_one⟩
  · change relationDistortion ({(o, p)} : Set (X × Y)) ≤ ((1 : ℝ≥0) : ℝ≥0∞)
    rw [← ENNReal.ofReal_coe_nnreal]
    apply (relationDistortion_le_ofReal_iff (NNReal.coe_nonneg _)).mpr
    intro a ha b hb
    simp [Set.mem_singleton_iff.mp ha, Set.mem_singleton_iff.mp hb]
  · intro x hx
    have hx' : x = o := by simpa using hx
    exact ⟨p, by simp [hx']⟩
  · intro y hy
    have hy' : y = p := by simpa using hy
    exact ⟨o, by simp [hy']⟩

/-- Pairwise ambient metrics on the full source and target spaces, with
vanishing origin separation and uniform approximation on each fixed ball. -/
theorem exists_pointed_pair_realizations
    {X : ℕ → Type u} {Y : Type v} [∀ i, MetricSpace (X i)] [MetricSpace Y]
    [∀ i, ProperSpace (X i)] [ProperSpace Y] (o : ∀ i, X i) (p : Y)
    (h : PointedApproxConverges X Y o p) :
    ∃ (Z : ℕ → Type (max u v)) (m : ∀ i, MetricSpace (Z i))
      (f : ∀ i, X i → Z i) (g : ∀ i, Y → Z i),
      letI : ∀ i, MetricSpace (Z i) := m
      (∀ i, Isometry (f i)) ∧ (∀ i, Isometry (g i)) ∧
      Tendsto (fun i => dist (f i (o i)) (g i p)) atTop (𝓝 0) ∧
      ∀ R : ℝ, 0 < R → ∀ δ : ℝ, 0 < δ →
        ∀ᶠ i in atTop,
          (∀ x ∈ Metric.closedBall (o i) R, ∃ y, dist (f i x) (g i y) < δ) ∧
          (∀ y ∈ Metric.closedBall p R, ∃ x, dist (g i y) (f i x) < δ) := by
  classical
  let P (i k : ℕ) := ∃ S : Set (X i × Y),
    IsPointedBallRelation (o i) p ((k : ℝ) + 1) (pairError k) S
  have hzero (i : ℕ) : P i 0 := by
    exact ⟨{(o i, p)}, by simpa only [Nat.cast_zero, zero_add] using
      singleton_pointed_relation (o i) p⟩
  have hevent (k : ℕ) : ∀ᶠ i in atTop, P i k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact Eventually.of_forall hzero
    · have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
      exact (pointedApproxConverges_iff_relations o p).mp h _ (by positivity) _
        (pairError_pos k) ((pairError_le_one k).trans_lt (by linarith))
  -- Cap each level by its sequence index. Every fixed level eventually qualifies.
  let level (i : ℕ) := Nat.findGreatest (P i) i
  have hlevel : Tendsto level atTop atTop := tendsto_atTop.mpr fun k => by
    filter_upwards [eventually_ge_atTop k, hevent k] with i hki hi
    exact Nat.le_findGreatest hki hi
  have hchosen (i : ℕ) : P i (level i) := Nat.findGreatest_spec (Nat.zero_le i) (hzero i)
  choose S hS using hchosen
  let a (i : ℕ) : ℝ := pairError (level i)
  have hne (i : ℕ) : (S i).Nonempty := ⟨(o i, p), (hS i).mem_basepoints⟩
  have ha (i : ℕ) : 0 < a i := NNReal.coe_pos.mpr (pairError_pos (level i))
  have hdis (i : ℕ) : relationDistortion (S i) ≤ ENNReal.ofReal (2 * a i) := by
    calc
      relationDistortion (S i) ≤ ((pairError (level i) : ℝ≥0) : ℝ≥0∞) :=
        (hS i).distortion_le
      _ = ENNReal.ofReal (a i) := ENNReal.ofReal_coe_nnreal.symm
      _ ≤ ENNReal.ofReal (2 * a i) := ENNReal.ofReal_le_ofReal (by linarith [ha i])
  let m (i : ℕ) : MetricSpace (X i ⊕ Y) := crossMetric (S i) (a i) (hne i) (ha i) (hdis i)
  have hmatched (i : ℕ) (x : X i) (y : Y) (hxy : (x, y) ∈ S i) :
      dist (Sum.inl x : X i ⊕ Y) (Sum.inr y) = a i :=
    crossMetric_dist_of_mem (hne i) (ha i) (hdis i) hxy
  refine ⟨fun i => X i ⊕ Y, m, fun _ => Sum.inl, fun _ => Sum.inr,
    fun i => crossMetric_isometry_inl (hne i) (ha i) (hdis i),
    fun i => crossMetric_isometry_inr (hne i) (ha i) (hdis i), ?_, ?_⟩
  · apply Metric.tendsto_nhds.mpr
    intro δ hδ
    filter_upwards [pairError_eventually_lt hlevel hδ] with i hi
    rw [hmatched i (o i) p (hS i).mem_basepoints, Real.dist_eq, sub_zero,
      abs_of_pos (ha i)]
    exact hi
  · intro R _ δ hδ
    obtain ⟨k, hk⟩ := exists_nat_gt R
    filter_upwards [hlevel.eventually (eventually_ge_atTop k),
      pairError_eventually_lt hlevel hδ] with i hik hiδ
    have hcast : (k : ℝ) ≤ (level i : ℝ) := by exact_mod_cast hik
    have hR : R ≤ (level i : ℝ) + 1 - a i := by
      linarith [pairError_le_one (level i)]
    constructor
    · intro x hx
      obtain ⟨y, hxy⟩ := (hS i).covers_left x (Metric.closedBall_subset_closedBall hR hx)
      exact ⟨y, (hmatched i x y hxy).trans_lt hiδ⟩
    · intro y hy
      obtain ⟨x, hxy⟩ := (hS i).covers_right y (Metric.closedBall_subset_closedBall hR hy)
      exact ⟨x, (dist_comm _ _).trans_lt ((hmatched i x y hxy).trans_lt hiδ)⟩

end Geo05
