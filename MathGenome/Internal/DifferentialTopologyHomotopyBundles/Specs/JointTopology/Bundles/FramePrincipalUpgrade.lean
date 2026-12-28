import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BSmoothPrincipal
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C1_2

noncomputable section
namespace JointTopology.Bundles.FramePrincipalUpgrade
open SmoothManifolds.ModelData SmoothManifolds.BundleData Frames FrameEquivalence
open Specs.Geo0702.Core.Principal

def statement : Prop :=
  ∀ {n d : ℕ} {X P G : Type} [TopologicalSpace X] [TopologicalSpace P]
    [TopologicalSpace G] [Group G] (S : Manifold n .euclidean X)
    {L : Manifold d .euclidean G} (H : LieStructure L) (B : PrincipalBundle G X P),
    (∀ i ∈ B.charts, ∀ j ∈ B.charts,
      IsSmooth (openManifold S (i.baseSet ∩ j.baseSet)
        (i.isOpen_baseSet.inter j.isOpen_baseSet)) L (i.transition j)) →
    ∃ D : SmoothPrincipalBundle S L H P, D.toPrincipalBundle = B

end JointTopology.Bundles.FramePrincipalUpgrade
