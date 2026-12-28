import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DSmoothHandle
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DCore

noncomputable section
namespace JointTopology.CriticalChange
open SmoothManifolds ModelData MorseData HandleData HandleBlock SmoothHandle Filter Topology Set
universe u
variable {n k q : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : Manifold n a M} {f : M → ℝ} {p : M}

def axis (q : ℕ) (x : Disk k) : Handle k q := (x, ⟨0, by simp⟩)

def old {X : Type*} (A : Set M) (j : X → M) (x : A) : ↥(A ∪ range j) :=
  ⟨x.val, Or.inl x.property⟩

def piece {X : Type*} (A : Set M) (j : X → M) (x : X) : ↥(A ∪ range j) :=
  ⟨j x, Or.inr ⟨x,rfl⟩⟩

/-- The embedded disk meets the old space precisely along its boundary.
The union carries the final topology of the two inclusions. -/
def Cell (A B : Set M) (j : Disk k → M) : Prop :=
  IsEmbedding j ∧ (∀ x, j x ∈ A ↔ ‖x.val‖ = 1) ∧
  IsQuotientMap (Sum.elim (old A j) (piece A j)) ∧
  A ∪ range j ⊆ B ∧
  ∃ H : unitInterval × B → B, CoreData.Strong (Subtype.val ⁻¹' (A ∪ range j)) H

def result : Prop :=
  ∀ {n k : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : Manifold n a M) (f : M → ℝ) (p : M) (d : ℝ),
    IsSmoothReal S f → IsNondegenerateCritical S f p → HasIndex S f p k → 0 < d →
    IsCompact (slab f (f p - d) (f p + d)) →
    (∀ z ∈ slab f (f p - d) (f p + d), z ∉ boundary S ∧ (IsCritical S f z → z = p)) →
    ∃ q, k + q = n ∧ ∃ L : LocalModel S f p k q, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      0 < ε ∧ ε < d ∧ Block L ε ∧ ShellData L ε ∧
      (n = 0 → slab f (f p - d) (f p + d) = {p} ∧ range (attach L ε) = {p}) ∧
      Cell (sublevel f (f p - ε)) (sublevel f (f p + ε)) (attach L ε ∘ axis q) ∧
      ∃ (C : Cut L ε) (D : Stages L ε C) (H : Attached L ε D)
        (F : D.W.body.X → D.T.body.X),
        IsDiffeomorphism D.W.body.smooth D.T.body.smooth F ∧
        ∀ x, f (D.A.i x) ≤ f p - d →
          D.T.i (F (H.step.old x)) = D.A.i x ∧ H.step.old x ∉ H.step.rounding.zone

end JointTopology.CriticalChange
