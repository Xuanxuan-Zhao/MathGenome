import Mathlib.Topology.Instances.CantorSet
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Topology.UnitInterval

noncomputable section
namespace Specs.JointAnalysis.AN08
universe u

instance cantorCompact : CompactSpace cantorSet := isCompact_iff_compactSpace.mp isCompact_cantorSet

def cantorImage : Prop :=
  ∀ (K : Type u) [MetricSpace K] [CompactSpace K] [Nonempty K],
    ∃ g : cantorSet → K, Continuous g ∧ Function.Surjective g

def cantorExtension : Prop :=
  ∀ (𝕜 : Type u) [RCLike 𝕜],
    ∃ E : C(cantorSet, 𝕜) →L[𝕜] C(unitInterval, 𝕜), ‖E‖ = 1 ∧
      (∀ f (a : cantorSet), E f ⟨a, cantorSet_subset_unitInterval a.property⟩ = f a) ∧
      ∀ f (a b : cantorSet), a < b →
        (∀ c : cantorSet, c ≤ a ∨ b ≤ c) →
        ∀ x t : unitInterval, x.val = (1 - t.val) * a.val + t.val * b.val →
          E f x = (1 - t.val) • f a + t.val • f b

end Specs.JointAnalysis.AN08
