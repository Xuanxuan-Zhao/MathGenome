import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.Smooth
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Localization.Partitions

namespace JointTopology.Contracts
open SmoothManifolds SmoothManifolds.PartitionData Set
universe u v

/-- P104-M01.06. The index type is that of the given cover. -/
def smoothPartitionType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : Manifold n a M) {ι : Type v} (U : ι → Set M),
    (∀ i, IsOpen (U i)) → (∀ x, ∃ i, x ∈ U i) →
    ∃ ρ : ι → M → ℝ, (∀ i, ScalarSmooth S.smoothStructure.val (ρ i)) ∧
      (∀ i x, ρ i x ∈ Icc (0 : ℝ) 1) ∧ LocallyFinite (fun i => tsupport (ρ i)) ∧
      (∀ x, ∑ᶠ i, ρ i x = 1) ∧ ∀ i, tsupport (ρ i) ⊆ U i

def smoothCutoffType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : Manifold n a M) (A U : Set M), IsClosed A → IsOpen U → A ⊆ U →
    ∃ χ : M → ℝ, ScalarSmooth S.smoothStructure.val χ ∧
      (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧
      (∃ V : Set M, IsOpen V ∧ A ⊆ V ∧ EqOn χ (fun _ => 1) V) ∧ tsupport χ ⊆ U

def compactSmoothCutoffType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : Manifold n a M) (A U : Set M), IsCompact A → IsOpen U → A ⊆ U →
    ∃ χ : M → ℝ, ScalarSmooth S.smoothStructure.val χ ∧
      (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧
      (∃ V : Set M, IsOpen V ∧ A ⊆ V ∧ EqOn χ (fun _ => 1) V) ∧
      tsupport χ ⊆ U ∧ IsCompact (tsupport χ)

end JointTopology.Contracts
