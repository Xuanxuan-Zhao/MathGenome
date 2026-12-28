import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SNormalSplit

namespace JointTopology.StableDataContracts
open SmoothManifolds ModelData AtlasData BundleData BundleOperationsData StableNormalDefs
noncomputable section

def existence : Prop :=
  ∀ {m : ℕ} {a : ModelKind} {X : Type} [TopologicalSpace X] (S : Manifold m a X),
    ∃ (n : ℕ) (T : Manifold n .euclidean (Euclidean n))
      (std : T.smoothStructure.val = maximalExtension (⊤ : ℕ∞) {fiberChart n})
      (i : X → Euclidean n) (hi : IsSmoothEmbedding S T i), Nonempty (EuclideanNormal std hi)

def splitting : Prop := NormalSplitContracts.splitType

def independence : Prop :=
  ∀ {m r s : ℕ} {a : ModelKind} {X : Type} [TopologicalSpace X]
    {S : Manifold m a X} {A : Manifold r .euclidean (Euclidean r)}
    {B : Manifold s .euclidean (Euclidean s)}
    {ha : A.smoothStructure.val = maximalExtension (⊤ : ℕ∞) {fiberChart r}}
    {hb : B.smoothStructure.val = maximalExtension (⊤ : ℕ∞) {fiberChart s}}
    {i : X → Euclidean r} {j : X → Euclidean s}
    {hi : IsSmoothEmbedding S A i} {hj : IsSmoothEmbedding S B j}
    (I : EuclideanNormal ha hi) (J : EuclideanNormal hb hj),
    letI := I.ambientRealization.space.topology
    letI := I.pullback.space.topology
    letI := I.quotient.topology
    letI := J.ambientRealization.space.topology
    letI := J.pullback.space.topology
    letI := J.quotient.topology
    StablyEquivalent I.quotient.bundle J.quotient.bundle

def naturality : Prop :=
  ∀ {m n r s : ℕ} {a b : ModelKind} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {S : Manifold m a X} {T : Manifold n b Y} {h : X → Y}, IsDiffeomorphism S T h →
    ∀ {A : Manifold r .euclidean (Euclidean r)} {B : Manifold s .euclidean (Euclidean s)}
    {ha : A.smoothStructure.val = maximalExtension (⊤ : ℕ∞) {fiberChart r}}
    {hb : B.smoothStructure.val = maximalExtension (⊤ : ℕ∞) {fiberChart s}}
    {i : X → Euclidean r} {j : Y → Euclidean s}
    {hi : IsSmoothEmbedding S A i} {hj : IsSmoothEmbedding T B j}
    (I : EuclideanNormal ha hi) (J : EuclideanNormal hb hj),
    letI := I.ambientRealization.space.topology
    letI := I.pullback.space.topology
    letI := I.quotient.topology
    letI := J.ambientRealization.space.topology
    letI := J.pullback.space.topology
    letI := J.quotient.topology
    Nonempty (PullbackBundle J.quotient.bundle S h) ∧
    ∀ P : PullbackBundle J.quotient.bundle S h,
      letI := P.space.topology
      StablyEquivalent I.quotient.bundle P.space.bundle

end
end JointTopology.StableDataContracts
