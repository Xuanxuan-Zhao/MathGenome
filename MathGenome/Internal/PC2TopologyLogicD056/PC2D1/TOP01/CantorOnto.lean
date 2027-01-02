import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.CantorOnto
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.TOP01.G1_8
import MathGenome.Internal.PointSetTopology.D10Topology.Ch18.CantorSurjection

universe u

namespace PC2D1.TOP01

open D10Topology.Ch18

/-- Decode each real Cantor point by its positive-indexed ternary digits. -/
private theorem cantorDecoder :
    ∃ d : cantorSet ≃ₜ (ℕ+ → Bool), ∀ x : cantorSet,
      (∑' n : ℕ+, 2 * (d x n).toNat / (3 : ℝ) ^ (n : ℕ)) = (x : ℝ) := by
  obtain ⟨h, hs⟩ := cantor_homeomorph
  refine ⟨h.symm, fun x => ?_⟩
  exact (hs (h.symm x)).symm.trans (congrArg Subtype.val (h.apply_symm_apply x))

theorem cantorOnto (X : Type u) [MetricSpace X] [CompactSpace X] [Nonempty X] :
    ∃ f : cantorSet → X, UniformContinuous f ∧ Function.Surjective f := by
  obtain ⟨d, _⟩ := cantorDecoder
  obtain ⟨g, hg, honto⟩ := cantor_surjection X
  letI : CompactSpace cantorSet := isCompact_iff_compactSpace.mp isCompact_cantorSet
  refine ⟨g ∘ d, Metric.uniformContinuous_iff.mpr ?_, honto.comp d.surjective⟩
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := compactUniformContinuity (g ∘ d) (hg.comp d.continuous) ε hε
  exact ⟨δ, hδ, fun {x y} => h x y⟩

end PC2D1.TOP01
