import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BDiagonal

noncomputable section
open CategoryTheory P202Specs.RelativeSingularChains P202Specs.CohomologyPairs
  SmoothManifolds ModelData AtlasData TangentData BundleOperationsData
  AbstractTubularData OrientationData
namespace JointTopology.BDiagonalVerticalSpec
open EmbeddingSpec ThomSpec BundleOrientationSpec BOrientationSpec NormalOrderSpec
  LocalSystems OrientationSpec BDiagonalSpec ThomClassSpec
attribute [local instance] normalTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

def verticalType : Prop :=
  ∀ {d : ℕ} {M : Type} [TopologicalSpace M] [CompactSpace M] [ConnectedSpace M]
    (S : Manifold d .euclidean M) (o : DetData.SmoothOrientation S), 0 < d → Even d →
    ∀ (s : SignedCharts S)
      (q : P202Specs.LocalOrientation.Orientation ℚ (P202Specs.LocalOrientation.forgetSmooth S)),
    RepresentsSignedCharts o.val s → Matches ℚ s q.val →
    ∀ (P : Manifold (d+d) .euclidean (M × M)), Diagonal.Product S S P →
    IsSmoothEmbedding S P (diag M) → IsClosed (Set.range (diag M)) →
    ∀ (N : NormalBundle S P (diag M)) (D : Comparison.Presentation (normalBundle N))
      (g : ∀ x, H D.V x), D.V.rank = d → identified N D g s → LocalChoice D.V g →
    ∀ (e : Lift D.V) (t : P202Specs.ThomClass.Orientation ℚ N D.V.rank),
    (∀ x, LiftCompatible D.V x (e x)) →
    (∀ x, ∃ j : ThomSpec.fiberPair D.V x ⟶ P202Specs.ThomClass.fiberPair N x,
      (∀ z, (j.map z).val = ⟨x,(D.e x).symm z.down⟩) ∧
      NormalOrderSpec.dual (diag M) N ℚ D x j (e x (g x)) (t.generator x)) →
    ∀ (C : relativeCohomology ℚ ℚ (supportPair (diag M)) D.V.rank)
      (y : cycles ℚ (supportPair (diag M)) (constLine ℚ (M × M)) D.V.rank),
    embedded ℚ N t C → represents ℚ (supportPair (diag M)) D.V.rank y.val.val C →
    ∀ b : coc ℚ (M × M) d, HEq b.val.val y.val.val →
    ∀ (x : M) (p : cycles ℚ (P202Specs.LocalOrientation.localPair M x) (constLine ℚ M) d),
    (∀ σ, p.val.val σ = b.val.val (Top03Specs.LocalSingular.postcompose
      (TopCat.ofHom (⟨fun y => (x,y),continuous_const.prodMk continuous_id⟩ : C(M,M × M))) σ)) →
    ∀ c, DiskSpec.Represents ℚ (P202Specs.LocalOrientation.localPair M x) c (q.val x) →
      ev (R := ℚ) p.val.val c = 1
end JointTopology.BDiagonalVerticalSpec
