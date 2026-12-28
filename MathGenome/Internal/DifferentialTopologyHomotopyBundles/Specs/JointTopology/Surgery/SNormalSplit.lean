import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SStableNormal

namespace JointTopology.NormalSplitContracts
open SmoothManifolds ModelData AtlasData BundleData BundleOperationsData TangentBundleData
  StableNormalDefs
noncomputable section

/-- The global Euclidean chart identifies the ambient tangent fibers.
The splitting respects both maps of the normal exact sequence. -/
def splitType : Prop :=
  ∀ {m n : ℕ} {a : ModelKind} {X : Type} [TopologicalSpace X]
    {S : Manifold m a X} {T : Manifold n .euclidean (Euclidean n)}
    (std : T.smoothStructure.val = maximalExtension (⊤ : ℕ∞) {fiberChart n})
    {i : X → Euclidean n} (hi : IsSmoothEmbedding S T i),
    Nonempty (EuclideanNormal std hi) ∧
    ∃ hc : fiberChart n ∈ T.smoothStructure.val,
    ∀ (N : EuclideanNormal std hi) {U : TangentBundleStructure S} (R : TangentRealization U),
    letI := R.space.topology
    letI := N.ambientRealization.space.topology
    letI := N.pullback.space.topology
    letI := N.quotient.topology
    ∃ (V : DirectSumBundle R.space.bundle N.quotient.bundle) (D : TrivialBundle S n),
    letI := V.space.topology
    letI := D.val.topology
    ∃ e : BundleDefs.Isomorphism V.space.bundle D.val.bundle,
    ∀ p : X,
      let C := N.ambientTangent.fiberCoordinates.equiv (fiberChart n) hc (i p) (Set.mem_univ _)
      (∀ v, e.val p (v, 0) = C (N.differential p v)) ∧
      (∀ z, (N.differential p).range.mkQ (C.symm (e.val p z)) = z.2)

end
end JointTopology.NormalSplitContracts
