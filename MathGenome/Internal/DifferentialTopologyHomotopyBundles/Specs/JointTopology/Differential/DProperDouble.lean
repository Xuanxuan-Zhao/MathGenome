import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DDoubles
import Mathlib.Topology.DiscreteSubset

namespace JointTopology.ProperDoubleData
open SmoothManifolds SmoothManifolds.ModelData DoubleData Set Topology
universe u v

def preimages {M : Type u} {N : Type v} (f : M → N) : Set M :=
  {x | ∃ y, DoublePair f x y}

def images {M : Type u} {N : Type v} (f : M → N) : Set N :=
  f '' preimages f

def ClosedLocallyFinite {X : Type*} [TopologicalSpace X] (s : Set X) : Prop :=
  IsClosed s ∧ IsDiscrete s ∧ (∀ x, ∃ U ∈ 𝓝 x, (U ∩ s).Finite) ∧
    ∀ K : Set X, IsCompact K → (K ∩ s).Finite

def localType : Prop :=
  ∀ {m : ℕ} {a b : ModelKind} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    (S : Manifold m a M) (T : Manifold (m+m) b N) (f : M → N),
    IsSmoothImmersion S T f → IsProper f →
    (∀ x y, DoublePair f x y → TransverseDouble S T f x y) →
    ClosedLocallyFinite (images f) ∧ ClosedLocallyFinite (preimages f)

def compactType : Prop :=
  ∀ {m : ℕ} {a b : ModelKind} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    [CompactSpace M] (S : Manifold m a M) (T : Manifold (m+m) b N) (f : M → N),
    IsSmoothImmersion S T f →
    (∀ x y, DoublePair f x y → TransverseDouble S T f x y) →
    (images f).Finite ∧ (preimages f).Finite

def sheetType : Prop :=
  ∀ {m n : ℕ} {a b : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N]
    (S : Manifold m a M) (T : Manifold n b N) (f : M → N),
    IsSmoothImmersion S T f → IsProper f → ∀ x, (∀ y, f y = f x → y = x) →
    ∀ U ∈ 𝓝 x, ∃ V : Set N, IsOpen V ∧ f x ∈ V ∧ f ⁻¹' V ⊆ U ∧
      IsEmbedding (fun p : ↥(f ⁻¹' V) => f p.val)
end JointTopology.ProperDoubleData
