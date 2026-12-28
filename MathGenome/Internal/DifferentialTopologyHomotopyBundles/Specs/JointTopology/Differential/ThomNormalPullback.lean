import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.C2_7

noncomputable section
namespace JointTopology.ThomNormalPullback
open CategoryTheory SmoothManifolds ModelData BundleOperationsData AbstractTubularData
open SmoothManifolds.MapData SmoothManifolds.AtlasData
open P202Specs.LocalOrientation P202Specs.CompactOrientation
open P202Specs.RelativeSingularChains P202Specs.CohomologyPairs P202Specs.ThomClass
open scoped Topology
attribute [local instance] normalTopology
set_option backward.isDefEq.respectTransparency false

def localPullbackType : Prop :=
  ∀ {n k : ℕ} {Y : Type} [TopologicalSpace Y]
    {T : JointTopology.Manifold n .euclidean Y} {s : Set Y}
    {B : JointTopology.Manifold k .euclidean s},
    k ≤ n → IsSmoothEmbedding B T Subtype.val →
    ∀ (N : NormalBundle B T Subtype.val) (K : TubularNeighborhood N),
    NormalCompatible N K → ∀ G : Y → NormalTotal N,
    ManifoldSmoothOn T.smoothStructure.val
      (normalBundle N).totalManifold.smoothStructure.val G K.target →
    (∀ y (hy : y ∈ K.target), G y = (K.homeomorph.symm ⟨y, hy⟩).val) →
    ∀ (p a b : s) (ha : p ∈ (normalBundle N).baseSet a)
      (hb : p ∈ (normalBundle N).baseSet b)
      (R : Type) [CommRing R] (w : P202Specs.ThomClass.Orientation R N (n-k))
      (u : relativeCohomology R R (ambientPair (@Subtype.val Y s)) ↑(n-k)),
    ThomSpec.embedded R N w u →
    ∀ g : relativeCohomology R R (modelPair.{0} (n-k)) ↑(n-k),
    (relativeCohomologyFunctor R R ↑(n-k)).map (fiberCoordinates N b p hb).op g =
      w.generator p →
    ∃ W ∈ 𝓝 p.val, ∀ (P : Pair.{0}) (j : P ⟶ ambientPair (@Subtype.val Y s)),
      (∀ t, j.map t ∈ W) →
      ∃ h : P ⟶ localPair (Euclidean (n-k)) 0,
        (∀ t, h.map t = fiberLinearCoordinates N b p hb
          ((fiberLinearCoordinates N a p ha).symm
            (((normalBundle N).trivialization a (G (j.map t))).2))) ∧
        (relativeCohomologyFunctor R R ↑(n-k)).map j.op u =
          (relativeCohomologyFunctor R R ↑(n-k)).map (h ≫ ThomCount.liftModel (n-k)).op g
end JointTopology.ThomNormalPullback
