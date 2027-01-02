import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.Samples
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.TOP01.G1_10
import Mathlib.Tactic.Linarith

namespace PC2D1.TOP01.Samples
universe u

theorem exists_samples {X : Type u} [MetricSpace X] (A : Set X) (hne : A.Nonempty) (hc : IsClosed A) :
    ∃ (φ : PartitionOfUnity (↥(Aᶜ)) (↥(Aᶜ)) Set.univ) (sample : ↥(Aᶜ) → A),
      (∀ i x, φ i x ∈ Set.Icc (0 : ℝ) 1) ∧
      (LocallyFinite fun i => closure {x | φ i x ≠ 0}) ∧
      (∀ i, closure {x | φ i x ≠ 0} ⊆ Metric.ball i (Metric.infDist i.val A / 3)) ∧
      (∀ x, ∑ i ∈ φ.finsupport x, φ i x = 1) ∧
      (∀ i, dist i.val (sample i).val < 2 * Metric.infDist i.val A) ∧
      ∀ x (a : A) i, φ i x ≠ 0 →
        dist (sample i).val a.val < (9 / 2 : ℝ) * dist x.val a.val := by
  have hp (i : ↥(Aᶜ)) : 0 < Metric.infDist i.val A :=
    (hc.notMem_iff_infDist_pos hne).mp i.property
  let U (i : ↥(Aᶜ)) := Metric.ball i (Metric.infDist i.val A / 3)
  have hU : Covers.OpenCover U :=
    ⟨fun x => ⟨x, Metric.mem_ball_self (div_pos (hp x) (by norm_num))⟩,
      fun _ => Metric.isOpen_ball⟩
  obtain ⟨φ, hr, hf, hs, hu⟩ := G1_10.metricPartition U hU
  have near (i : ↥(Aᶜ)) : ∃ b : A, dist i.val b.val < 2 * Metric.infDist i.val A := by
    obtain ⟨b, hb, hd⟩ := (Metric.infDist_lt_iff (x := i.val)
      (r := 2 * Metric.infDist i.val A) hne).mp (by linarith [hp i])
    exact ⟨⟨b, hb⟩, hd⟩
  choose sample hsample using near
  refine ⟨φ, sample, hr, hf, hs, hu, hsample, ?_⟩
  intro x a i hix
  have hx : dist x.val i.val < Metric.infDist i.val A / 3 :=
    Metric.mem_ball.mp (hs i (subset_closure hix))
  rw [dist_comm] at hx
  have ha := Metric.infDist_le_dist_of_mem (x := i.val) a.property
  have hb := hsample i
  rw [dist_comm] at hb
  linarith only [hx, ha, hb, dist_triangle i.val x.val a.val,
    dist_triangle (sample i).val i.val a.val]

end PC2D1.TOP01.Samples
