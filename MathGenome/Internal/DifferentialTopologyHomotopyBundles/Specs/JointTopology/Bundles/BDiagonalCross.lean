import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BDiagonal
noncomputable section
open CategoryTheory P202Specs.RelativeSingularChains P202Specs.SingularChains
  P202Specs.CompactOrientation SmoothManifolds ModelData AtlasData TangentData
  BundleOperationsData AbstractTubularData OrientationData
namespace JointTopology.BDiagonalCrossSpec
open BDiagonalSpec
open EmbeddingSpec ThomSpec BundleOrientationSpec BOrientationSpec NormalOrderSpec
  LocalSystems OrientationSpec
attribute [local instance] normalTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000
def crossType : Prop :=
  ∀ {d : ℕ} {M : Type} [TopologicalSpace M] [CompactSpace M] [ConnectedSpace M]
    (S : Manifold d .euclidean M) (o : DetData.SmoothOrientation S), 0 < d → Even d →
    ∀ (s : SignedCharts S)
      (q : P202Specs.LocalOrientation.Orientation ℚ (P202Specs.LocalOrientation.forgetSmooth S)),
      RepresentsSignedCharts o.val s → Matches ℚ s q.val →
      ∀ b : coc ℚ (M × M) d,
      (∀ σ, inside (supportPair (diag M)) σ → (b.val.val σ : ℚ) = 0) →
      let test := fun (x : M) (p : cycles ℚ (P202Specs.LocalOrientation.localPair M x) (constLine ℚ M) d) =>
          (∀ σ, p.val.val σ = b.val.val (Top03Specs.LocalSingular.postcompose
            (TopCat.ofHom (⟨fun y => (x,y),continuous_const.prodMk continuous_id⟩ : C(M,M × M))) σ)) ∧
          (∀ c, DiskSpec.Represents ℚ (P202Specs.LocalOrientation.localPair M x) c (q.val x) → ev (R := ℚ) p.val.val c = 1)
      (∀ x, ∃ p, test x p) →
      ∀ x p, test x p →
          ∀ (z : Chains ℚ (TopCat.of M) d) (u : P202Specs.LocalOrientation.SupportedGroup ℚ M Set.univ d),
            DiskSpec.Represents ℚ (P202Specs.LocalOrientation.supportedPair M Set.univ) z u →
            HasLocalValues ℚ q.val Set.univ u →
            let f := TopCat.ofHom (ContinuousMap.fst : C(M × M,M))
            let pull := fun (h : TopCat.of (M × M) ⟶ TopCat.of M) (k : ℕ)
              (a : Cochain (X := TopCat.of M) (constLine ℚ M) k) =>
                CupCapSpec.restrictAlong h (A := constLine ℚ M) a
            let integrate := fun (a : Cochain (X := TopCat.of (M × M)) (constLine ℚ (M × M)) d) =>
              ev (R := ℚ) (left (X := TopCat.of (M × M)) (constLine ℚ (M × M)) rfl a b.val.val) (DiskSpec.cross ℚ z z)
            integrate (pull f d p.val.val) = 1
end JointTopology.BDiagonalCrossSpec
