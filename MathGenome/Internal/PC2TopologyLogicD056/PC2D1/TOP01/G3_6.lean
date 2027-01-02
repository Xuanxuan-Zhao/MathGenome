import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.G3_6
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.TOP01.G3_2
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.TOP01.CantorOnto
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.TOP01.SmallGapPaths
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.TOP01.GapPasting
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Analysis.LocallyConvex.WithSeminorms

universe u
namespace PC2D1.TOP01

theorem hahnMazurkiewicz (X : Type u) [TopologicalSpace X] [Nonempty X]
    [TopologicalSpace.MetrizableSpace X] :
    (∃ f : unitInterval → X, Continuous f ∧ Function.Surjective f) ↔
      CompactSpace X ∧ ConnectedSpace X ∧ LocallyConnectedSpace X := by
  constructor
  · rintro ⟨f, hf, hs⟩
    letI : LocallyPathConnectedSpace unitInterval :=
      (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
    exact ⟨hs.compactSpace hf, hs.connectedSpace hf,
      G3_2.locallyConnected_quotient_image
        (Topology.IsQuotientMap.of_surjective_continuous hs hf)⟩
  · rintro ⟨hc, hconn, hloc⟩
    letI : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
    obtain ⟨g, hg, hs⟩ := cantorOnto X
    obtain ⟨e, p, hp⟩ := smallGapPaths X g hg
    obtain ⟨F, hF, hfg, _⟩ := GapPasting.paste g hg.continuous e p (by
      intro ε hε
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (show (1 / 2 : ℝ) < 1 by norm_num)
      obtain ⟨δ, hd, hb⟩ := hp (n + 1) (Nat.succ_pos n)
      refine ⟨δ, hd, fun i hi => (hb i hi).trans_le ?_⟩
      rw [pow_succ]
      exact (mul_le_of_le_one_right (by positivity) (by norm_num)).trans hn.le)
    refine ⟨F, hF, fun x => ?_⟩
    obtain ⟨t, rfl⟩ := hs x
    exact ⟨_, hfg t⟩

end PC2D1.TOP01
