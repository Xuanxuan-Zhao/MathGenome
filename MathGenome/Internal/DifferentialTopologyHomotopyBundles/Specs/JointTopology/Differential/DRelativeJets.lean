import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.C4_2
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DBaire
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DJetTest

namespace JointTopology.RelativeJets
open SmoothManifolds Set
universe u v w
variable {m n l : ℕ} {a b c : ModelKind} {M : Type u} {N : Type v} {Y : Type w}
  [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace Y]
  {S : Manifold m a M} {T : Manifold n b N} {A : Manifold l c Y}

abbrev Fixed (S : Manifold m a M) (T : Manifold n b N) (C : Set M) (h : M → N) :=
  {f : SmoothMaps S T | EqOn f.val h C}

/-- Use one possibly disconnected source, so pairs include points on different arcs.
The comparison map may be any smooth map, in particular an immersion. -/
def Good (C : Set M) (P : Set N) (g : SmoothMaps A T) (f : SmoothMaps S T) : Prop :=
  (∀ k ≤ min m n, m < (m-k)*(n-k) → ∀ x ∉ C,
    jetExtension 1 f x ∉ RankJets.locus S T k) ∧
  (m < n → ∀ x ∉ C, f.val x ∉ P) ∧
  (m+m < n → ∀ x y, x ≠ y → (x ∉ C ∨ y ∉ C) → f.val x ≠ f.val y) ∧
  (m+l < n → ∀ x ∉ C, ∀ y, f.val x ≠ g.val y)

def avoidanceType : Prop :=
  ∀ {m n l : ℕ} {a b c : ModelKind} {M : Type u} {N : Type v} {Y : Type w}
    [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace Y]
    {S : Manifold m a M} {T : Manifold n b N} {A : Manifold l c Y},
    IsBoundaryless S → IsBoundaryless T → IsBoundaryless A →
    ∀ (C : Set M), IsClosed C → ∀ (h : M → N) (P : Set N), P.Countable →
    ∀ g : SmoothMaps A T,
    letI := smoothTopology S T
    let U := {f : Fixed S T C h | Good C P g f.val}
    IsGδ U ∧ Dense U

def agreementType : Prop :=
  ∀ {m n : ℕ} {a b : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N] {S : Manifold m a M} {T : Manifold n b N},
    IsBoundaryless S → IsBoundaryless T →
    ∀ (C : Set M) (f g : SmoothMaps S T), EqOn f.val g.val C →
    ∀ r, EqOn (jetExtension r f) (jetExtension r g) (closure (interior C))
end JointTopology.RelativeJets
