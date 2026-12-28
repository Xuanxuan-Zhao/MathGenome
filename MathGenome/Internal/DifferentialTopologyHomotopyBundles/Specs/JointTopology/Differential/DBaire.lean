import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DMapComplete

namespace JointTopology.MapContracts
open SmoothManifolds SmoothManifolds.ModelData SmoothManifolds.BoundaryInverseData Topology TopologicalSpace Set
universe u v

def countableTests (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ U : ℕ → Set X, (∀ i, IsOpen (U i)) → (∀ i, Dense (U i)) → Dense (⋂ i, U i)

def closedRealizationType : Prop :=
  ∀ {m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {n : ℕ} {b : ModelKind} {N : Type v} [TopologicalSpace N]
    (S : Manifold m a M) (T : Manifold n b N),
    IsBoundaryless S → IsBoundaryless T →
    letI := smoothTopology S T
    ∃ R : Manifold (2*n+1) .euclidean (Euclidean (2*n+1)),
      euclideanChart _ ∈ R.smoothStructure.val ∧
      ∃ i : N → Euclidean (2*n+1), IsSmoothEmbedding T R i ∧ IsProper i ∧ IsClosed (range i) ∧
        letI := smoothTopology S R
        ∃ F : SmoothMaps S T → SmoothMaps S R, (∀ f, (F f).val = i ∘ f.val) ∧
          IsClosedEmbedding F ∧ range F = {g | ∀ x, g.val x ∈ range i}

def completeTestsType : Prop :=
  ∀ {m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {n : ℕ} {b : ModelKind} {N : Type v} [TopologicalSpace N]
    (S : Manifold m a M) (T : Manifold n b N),
    IsBoundaryless S → IsBoundaryless T →
    letI := smoothTopology S T
    IsCompletelyMetrizableSpace (SmoothMaps S T) ∧ countableTests (SmoothMaps S T)

def fixedTestsType : Prop :=
  ∀ {m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {n : ℕ} {b : ModelKind} {N : Type v} [TopologicalSpace N]
    (S : Manifold m a M) (T : Manifold n b N),
    IsBoundaryless S → IsBoundaryless T →
    letI := smoothTopology S T
    ∀ (C : Set M) (h : M → N),
      let A := {f : SmoothMaps S T | EqOn f.val h C}
      IsClosed A ∧ IsCompletelyMetrizableSpace A ∧ countableTests A

def bandTestsType : Prop :=
  ∀ {m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : Manifold m a M) (T : Manifold 1 .euclidean ℝ),
    IsBoundaryless S → IsBoundaryless T →
    letI := smoothTopology S T
    ∀ u₀ : SmoothMaps S T,
      let A := {f : SmoothMaps S T | ∀ x, |f.val x - u₀.val x| ≤ 1}
      IsClosed A ∧ IsCompletelyMetrizableSpace A ∧ countableTests A

end JointTopology.MapContracts
