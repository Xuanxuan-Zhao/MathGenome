import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.C05_NET
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.NetBounds
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.FieldSimp

open MeasureTheory Metric

namespace JointAnalysis.AN08

private theorem packing_bound {k : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (s : Finset (EuclideanSpace ℝ (Fin k)))
    (hs : ∀ x ∈ s, ‖x‖ = 1)
    (sep : (s : Set (EuclideanSpace ℝ (Fin k))).Pairwise fun x y => δ < dist x y) :
    (s.card : ℝ) ≤ (1 + 2 / δ) ^ k := by
  let E := EuclideanSpace ℝ (Fin k)
  let μ : Measure E := volume
  have hd : (s : Set E).PairwiseDisjoint (fun x => ball x (δ / 2)) := by
    intro x hx y hy hne
    apply ball_disjoint_ball
    rw [add_halves]
    exact (sep hx hy hne).le
  have sub : (⋃ x ∈ s, ball x (δ / 2)) ⊆ ball (0 : E) (1 + δ / 2) := by
    intro z hz
    obtain ⟨x, hx, h⟩ := Set.mem_iUnion₂.mp hz
    apply mem_ball.mpr
    have ht := dist_triangle z x 0
    rw [dist_zero_right x, hs x hx] at ht
    exact ht.trans_lt (by rw [add_comm (1 : ℝ)]; exact add_lt_add_left (mem_ball.mp h) _)
  have hp : 0 < μ.real (ball (0 : E) (δ / 2)) :=
    ENNReal.toReal_pos (measure_ball_pos μ _ (half_pos hδ)).ne' measure_ball_lt_top.ne
  apply le_of_mul_le_mul_right _ hp
  have h := measureReal_mono (μ := μ) sub measure_ball_lt_top.ne
  rw [measureReal_biUnion_finset hd (fun _ _ => measurableSet_ball)
    (fun _ _ => measure_ball_lt_top.ne)] at h
  simp_rw [Measure.addHaar_real_ball_center μ _ (δ / 2)] at h
  rw [Finset.sum_const, nsmul_eq_mul] at h
  refine h.trans_eq ?_
  have hr : 0 < 1 + 2 / δ := by positivity
  rw [show 1 + δ / 2 = (1 + 2 / δ) * (δ / 2) by field_simp; ring,
    measureReal_def, Measure.addHaar_ball_mul_of_pos μ _ hr,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le _)]
  simp [E, measureReal_def]

universe u v w

theorem finiteNetControls : Specs.JointAnalysis.AN08.finiteNetControls.{u,v,w} := by
  classical
  refine ⟨@netBounds.{u,v,w}, ?_⟩
  intro k δ hδ _
  let E := EuclideanSpace ℝ (Fin k)
  let sizes : Set ℕ := {n | ∃ s : Finset E, (∀ x ∈ s, ‖x‖ = 1) ∧
    (s : Set E).Pairwise (fun x y => δ < dist x y) ∧ s.card = n}
  have hne : sizes.Nonempty := ⟨0, ∅, by simp, by simp, rfl⟩
  have hb : BddAbove sizes := by
    refine ⟨⌊(1 + 2 / δ) ^ k⌋₊, ?_⟩
    rintro n ⟨s, hs, sep, rfl⟩
    exact Nat.le_floor (packing_bound hδ s hs sep)
  obtain ⟨s, hs, sep, hc⟩ := Nat.sSup_mem hne hb
  refine ⟨s, hs, ?_, packing_bound hδ s hs sep⟩
  intro x hx
  by_contra! h
  have far (v : E) (hv : v ∈ s) : δ < dist x v := by
    rw [dist_eq_norm]
    exact h v hv
  have hn : x ∉ s := fun hx' => by simpa [hδ.not_gt] using far x hx'
  have hi : (insert x s).card ∈ sizes := by
    refine ⟨insert x s, ?_, ?_, rfl⟩
    · intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact hx
      · exact hs y hy
    · rw [Finset.coe_insert]
      exact sep.insert fun y hy _ => ⟨far y hy, by rw [dist_comm]; exact far y hy⟩
  have hl := le_csSup hb hi
  rw [Finset.card_insert_of_notMem hn, hc] at hl
  exact Nat.not_succ_le_self _ hl

end JointAnalysis.AN08
