import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.DSubbundles
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.Partition

namespace JointTopology.AffineLift
open SmoothManifolds ModelData AtlasData BundleData PartitionData Set
universe u v w z t l

/-- Local frames identify the two fibers with V and W. Only the central
map needs to be onto. -/
def localInverseType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M] (S : Manifold n a M)
    {V : Type v} {W : Type w} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] (O : Set M) (T : M → V →L[ℝ] W) (p : M),
    IsOpen O → p ∈ O → SmoothOnBase S T O → Function.Surjective (T p) →
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ U ⊆ O ∧
      ∃ R : M → W →L[ℝ] V, SmoothOnBase S R U ∧
        ∀ q ∈ U, ∀ y, T q (R q y) = y

/-- K may be the kernel of the compatibility map. The inverse on K
is supplied as the restriction of a smooth ambient operator. -/
def subspaceInverseType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M] (S : Manifold n a M)
    {V : Type v} {W : Type w} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] (O : Set M) (T : M → V →L[ℝ] W) (p : M)
    (K : M → Submodule ℝ W) (k : ℕ),
    IsOpen O → p ∈ O → SmoothOnBase S T O →
    (∀ q ∈ O, LinearMap.range (T q).toLinearMap = K q) →
    (∀ q ∈ O, Module.finrank ℝ (K q) = k) →
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ U ⊆ O ∧
      ∃ R : M → W →L[ℝ] V, SmoothOnBase S R U ∧
        ∀ q ∈ U, ∀ y ∈ K q, T q (R q y) = y

/-- At p the index J p lists just the equations required there.
Local sections can take arbitrary values outside their assigned sets. -/
def glueType : Prop :=
  ∀ {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : Manifold n a M} {ι : Type v} {E : M → Type w}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
    (B : SmoothVectorBundle S r ι E) {I : Type z} (U : I → Set M)
    (s : I → ∀ p, E p) {J : M → Type t} {F : ∀ p, J p → Type l}
    [∀ p j, AddCommGroup (F p j)] [∀ p j, Module ℝ (F p j)]
    (A : ∀ p j, E p →ₗ[ℝ] F p j) (b : ∀ p j, F p j),
    (∀ i, IsOpen (U i)) → (∀ p, ∃ i, p ∈ U i) →
    (∀ i c, SmoothOnBase S (fun p => (B.trivialization c ⟨p, s i p⟩).2)
      (U i ∩ B.baseSet c)) →
    (∀ i p, p ∈ U i → ∀ j, A p j (s i p) = b p j) →
    ∃ ρ : I → M → ℝ, IsSmoothPartition S.smoothStructure.val ρ ∧
      (∀ i, tsupport (ρ i) ⊆ U i) ∧
      ∃ X : ∀ p, E p, BundleDefs.IsSmoothSection B X ∧
        (∀ p, X p = ∑ᶠ i, ρ i p • s i p) ∧ ∀ p j, A p j (X p) = b p j

end JointTopology.AffineLift
