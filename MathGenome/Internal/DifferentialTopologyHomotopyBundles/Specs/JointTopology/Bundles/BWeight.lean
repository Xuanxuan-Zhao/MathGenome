import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BNumeration

namespace JointTopology.Bundles
universe u
variable {X : Type u}

/-- Slot n represents the paper's positive index n+1. -/
noncomputable def weightCut (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ (n + 3)

noncomputable def reducedWeight (t : ℕ → X → ℝ) (n : ℕ) (x : X) : ℝ :=
  max 0 (t n x - weightCut n)

noncomputable def partitionWeight (t : ℕ → X → ℝ) (n : ℕ) (x : X) : ℝ :=
  2 * min (reducedWeight t n x)
    (max 0 (1 / 2 - ∑ j ∈ Finset.range n, reducedWeight t j x))

def Expected.weightPartition : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] (t : ℕ → X → ℝ),
    (∀ n, Continuous (t n)) → (∀ n x, 0 ≤ t n x) →
    (∀ x, (Function.support fun n => t n x).Finite) →
    (∀ x, ∑ᶠ n, t n x = 1) →
    ∃ ρ : PartitionOfUnity ℕ X Set.univ,
      (∀ n x, ρ n x = partitionWeight t n x) ∧
      (∀ n, tsupport (ρ n) ⊆ {x | weightCut n ≤ t n x}) ∧
      ρ.IsSubordinate (fun n => {x | 0 < t n x})
end JointTopology.Bundles
