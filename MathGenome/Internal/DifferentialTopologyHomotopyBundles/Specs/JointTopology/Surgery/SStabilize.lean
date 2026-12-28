import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SStableNormal

namespace JointTopology.StabilizeContracts
open SmoothManifolds ModelData AtlasData BundleData BundleOperationsData StableNormalDefs
universe u v w z t l h

def stableRefl : Prop :=
  ∀ {m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : Manifold m a M}
    {p : ℕ} {ι : Type v} {E : M → Type w}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean p) E)]
    (B : SmoothVectorBundle S p ι E),
    StablyEquivalent B B
def stableSymm : Prop :=
  ∀ {m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : Manifold m a M}
    {p : ℕ} {ι : Type v} {E : M → Type w}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean p) E)]
    (B : SmoothVectorBundle S p ι E)
    {q : ℕ} {κ : Type z} {F : M → Type t}
    [∀ x, AddCommGroup (F x)] [∀ x, Module ℝ (F x)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean q) F)]
    (C : SmoothVectorBundle S q κ F),
    StablyEquivalent B C → StablyEquivalent C B
def stableTrans : Prop :=
  ∀ {m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : Manifold m a M}
    {p : ℕ} {ι : Type v} {E : M → Type w}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean p) E)]
    (B : SmoothVectorBundle S p ι E)
    {q : ℕ} {κ : Type z} {F : M → Type t}
    [∀ x, AddCommGroup (F x)] [∀ x, Module ℝ (F x)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean q) F)]
    (C : SmoothVectorBundle S q κ F)
    {d : ℕ} {τ : Type l} {G : M → Type h}
    [∀ x, AddCommGroup (G x)] [∀ x, Module ℝ (G x)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean d) G)]
    (D : SmoothVectorBundle S d τ G),
    StablyEquivalent B C → StablyEquivalent C D → StablyEquivalent B D
def compareSplittings : Prop :=
  ∀ {m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : Manifold m a M}
    {p : ℕ} {ι : Type v} {E : M → Type w}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean p) E)]
    (B : SmoothVectorBundle S p ι E)
    {q : ℕ} {κ : Type z} {F : M → Type t}
    [∀ x, AddCommGroup (F x)] [∀ x, Module ℝ (F x)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean q) F)]
    (C : SmoothVectorBundle S q κ F)
    {d : ℕ} {τ : Type l} {G : M → Type h}
    [∀ x, AddCommGroup (G x)] [∀ x, Module ℝ (G x)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean d) G)]
    (D : SmoothVectorBundle S d τ G)
    {r s : ℕ} (R : TrivialBundle S r) (U : TrivialBundle S s)
    (L : DirectSumBundle D B) (K : DirectSumBundle D C),
  letI := R.val.topology
  letI := U.val.topology
  letI := L.space.topology
  letI := K.space.topology
  Nonempty (BundleDefs.Isomorphism L.space.bundle R.val.bundle) →
  Nonempty (BundleDefs.Isomorphism K.space.bundle U.val.bundle) →
  ∃ (X : DirectSumBundle B U.val.bundle) (Y : DirectSumBundle R.val.bundle C),
    letI := X.space.topology
    letI := Y.space.topology
    Nonempty (BundleDefs.Isomorphism X.space.bundle Y.space.bundle)

end JointTopology.StabilizeContracts
