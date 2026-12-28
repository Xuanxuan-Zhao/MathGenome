import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BDiagonal
noncomputable section
open CategoryTheory P202Specs.RelativeSingularChains P202Specs.SingularChains
  P202Specs.CompactOrientation SmoothManifolds ModelData AtlasData TangentData
  BundleOperationsData AbstractTubularData OrientationData
namespace JointTopology.BDiagonalSpec
open EmbeddingSpec ThomSpec BundleOrientationSpec BOrientationSpec NormalOrderSpec
  LocalSystems OrientationSpec
attribute [local instance] normalTopology
set_option backward.isDefEq.respectTransparency false

def projectionType : Prop :=
  ∀ {d : ℕ} {M : Type} [TopologicalSpace M] [CompactSpace M] [ConnectedSpace M]
    (S : Manifold d .euclidean M) (o : DetData.SmoothOrientation S), 0 < d → Even d →
    ∀ (P : Manifold (d+d) .euclidean (M × M)), Diagonal.Product S S P →
    IsSmoothEmbedding S P (diag M) → IsClosed (Set.range (diag M)) →
    ∀ (N : NormalBundle S P (diag M)) (D : Comparison.Presentation (normalBundle N))
      (O : BOrientationSpec.Orientation D.V) (g : ∀ x, H D.V x)
      (t : constLine ℤ M ≅ O.system) (hp : 0 < D.V.rank) (s : SignedCharts S)
      (q : P202Specs.LocalOrientation.Orientation ℚ (P202Specs.LocalOrientation.forgetSmooth S)),
      D.V.rank = d → RepresentsSignedCharts o.val s → Matches ℚ s q.val →
      identified N D g s → LocalChoice D.V g →
      (∀ x, t.hom.app ⟨x⟩ (1 : ℤ) = O.fiber x (g x)) →
      ∀ b : coc ℚ (M × M) d, pushEuler N D O g t hp ℚ b →
      ∀ (x : M) (p : cycles ℚ (P202Specs.LocalOrientation.localPair M x) (constLine ℚ M) d),
        (∀ c, DiskSpec.Represents ℚ (P202Specs.LocalOrientation.localPair M x) c (q.val x) →
          ev (R := ℚ) p.val.val c = 1) →
        ∀ (z : Chains ℚ (TopCat.of M) d) (u : P202Specs.LocalOrientation.SupportedGroup ℚ M Set.univ d),
          DiskSpec.Represents ℚ (P202Specs.LocalOrientation.supportedPair M Set.univ) z u →
          HasLocalValues ℚ q.val Set.univ u →
          ev (R := ℚ) (left (X := TopCat.of (M × M)) (constLine ℚ (M × M)) rfl
            (CupCapSpec.restrictAlong (TopCat.ofHom (ContinuousMap.fst : C(M × M,M)))
              (A := constLine ℚ M) p.val.val) b.val.val) (DiskSpec.cross ℚ z z) = 1 →
          pairings b x z p
end JointTopology.BDiagonalSpec
