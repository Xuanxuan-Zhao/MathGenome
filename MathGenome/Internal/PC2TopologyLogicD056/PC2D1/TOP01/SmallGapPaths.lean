import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.SmallGapPaths
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.TOP01.G3_4
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.TOP01.CantorGaps
import Mathlib.Topology.Order.IsLUB

namespace PC2D1.TOP01
open CantorGaps Filter
open scoped Topology

theorem smallGapPaths (X : Type*) [MetricSpace X] [CompactSpace X] [ConnectedSpace X]
    [LocallyConnectedSpace X] (g : cantorSet → X) (hg : UniformContinuous g) :
    ∃ h : ∀ i : Index, lo i ∈ cantorSet ∧ hi i ∈ cantorSet,
    ∃ p : ∀ i : Index, Path (g ⟨lo i, (h i).1⟩) (g ⟨hi i, (h i).2⟩),
      ∀ N : ℕ, 1 ≤ N → ∃ τ : ℝ, 0 < τ ∧ ∀ i : Index, hi i - lo i < τ →
        Metric.diam (Set.range (p i)) < (1 / 2 : ℝ) ^ N := by
  classical
  let a : Index → cantorSet := fun i => ⟨lo i, (endpoints i).1⟩
  let b : Index → cantorSet := fun i => ⟨hi i, (endpoints i).2⟩
  obtain ⟨small, join⟩ := uniformlySmallPaths X
  have scale (n : ℕ) : ∃ d : ℝ, 0 < d ∧ ∀ i : Index, hi i - lo i < d →
      ∃ p : Path (g (a i)) (g (b i)), Metric.diam (Set.range p) < (1 / 2 : ℝ) ^ n := by
    obtain ⟨η, hη, path⟩ := small ((1 / 2 : ℝ) ^ n) (by positivity)
    obtain ⟨d, hd, bound⟩ := Metric.uniformContinuous_iff.mp hg η hη
    refine ⟨d, hd, fun i hi' => path _ _ (bound ?_)⟩
    rw [dist_comm]
    change dist (hi i) (lo i) < d
    rwa [Real.dist_eq, abs_of_pos (sub_pos.mpr (lengths i).2)]
  choose d hd paths using scale
  -- Thin a decreasing null sequence to meet all uniform continuity bounds.
  obtain ⟨u, hu, pos, lim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  obtain ⟨φ, mono, sub⟩ := extraction_forall_of_eventually
    (P := fun n k => u k < d n) (fun n => lim.eventually (gt_mem_nhds (hd n)))
  let τ := u ∘ φ
  have dec : StrictAnti τ := hu.comp_strictMono mono
  have zero : Tendsto τ atTop (𝓝 0) := lim.comp mono.tendsto_atTop
  have selectPath (i : Index) : ∃ p : Path (g (a i)) (g (b i)),
      ∀ N : ℕ, 1 ≤ N → hi i - lo i < τ N →
        Metric.diam (Set.range p) < (1 / 2 : ℝ) ^ N := by
    let S := {n : ℕ | 1 ≤ n ∧ hi i - lo i < τ n}
    by_cases h : S.Nonempty
    · obtain ⟨k, hk⟩ :=
        (zero.eventually (gt_mem_nhds (sub_pos.mpr (lengths i).2))).exists
      have bd : BddAbove S := by
        refine ⟨k, fun n hn => le_of_not_gt fun hkn => ?_⟩
        exact ((dec hkn).trans hk).not_gt hn.2
      have best : sSup S ∈ S := Nat.sSup_mem h bd
      obtain ⟨p, hp⟩ := paths (sSup S) i (best.2.trans (sub _))
      exact ⟨p, fun N hN hgap => hp.trans_le (pow_le_pow_of_le_one
        (by norm_num) (by norm_num) (le_csSup bd (show N ∈ S from ⟨hN, hgap⟩)))⟩
    · obtain ⟨p⟩ := join inferInstance (g (a i)) (g (b i))
      exact ⟨p, fun N hN hgap => (h ⟨N, hN, hgap⟩).elim⟩
  choose p hp using selectPath
  exact ⟨endpoints, p, fun N hN => ⟨τ N, pos (φ N), fun i => hp i N hN⟩⟩

end PC2D1.TOP01
