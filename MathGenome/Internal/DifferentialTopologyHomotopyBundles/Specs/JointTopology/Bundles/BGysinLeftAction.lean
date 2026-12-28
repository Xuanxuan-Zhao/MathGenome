import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C2_6

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open CategoryTheory P202Specs.AlexanderWhitney P202Specs.RelativeSingularChains
open Top03Specs.LocalSingular (vertex)
open scoped TensorProduct
namespace JointTopology.GysinLeftActionSpec
open EmbeddingSpec
open ThomClassSpec ThomSpec LocalSystems BundleOrientationSpec BOrientationSpec
  SmoothManifolds ModelData AtlasData BundleOperationsData AbstractTubularData
  BundleMetricData TubeContracts Set
attribute [local instance] normalTopology
universe u v w w'


def projectionType : Prop :=
  ∀ {m n : ℕ} {P M : Type w} [TopologicalSpace P] [TopologicalSpace M]
    (T : Manifold m .euclidean P) (S : Manifold n .euclidean M) (i : C(P,M)),
    IsSmoothEmbedding T S i → IsClosed (range i) →
    ∀ (N : NormalBundle T S i) (D : Comparison.Presentation (normalBundle N)),
    0 < D.V.rank → ∀ (O : Orientation D.V) (R : Type u) [CommRing R]
    (L : System.{u,v} R M) (A : TubularNeighborhood N), NormalCompatible N A →
    ∀ j : (tubePair i N A).space ⟶ (punctured D.V).space,
    (∀ z : A.domain, j z = ⟨z.val.proj, D.e z.val.proj z.val.snd⟩) →
    ContinuousMap.Homotopy (j ≫ projection D.V ≫ TopCat.ofHom i).hom (chartMap i N A).hom →
    ∀ (scaleMap : ∀ z : A.domain, (output i L N D O).obj ⟨j z⟩ ≃ₗ[R] L.obj ⟨chartMap i N A z⟩),
    (∀ (x y : FundamentalGroupoid (tubePair i N A).space) (p : x ⟶ y)
      (a : (output i L N D O).obj ⟨j x.as⟩),
      scaleMap y.as ((pullback j (output i L N D O)).map p a) =
        (pullback (chartMap i N A) L).map p (scaleMap x.as a)) →
    (∀ z : A.domain, ∃
        (p : Path (i (j z : D.V.Total).proj) (chartMap i N A z)),
      (∀ t, ∃ h, p t = (A.homeomorph ⟨normalScale N t.val z.val,h⟩).val) ∧
      ∀ a : H D.V (j z : D.V.Total).proj, P202Specs.LocalOrientation.IsGenerator ℤ a →
      ∀ y : L.obj ⟨i (j z : D.V.Total).proj⟩,
        let o := BundleOrientationSpec.image D.V O R (j z : D.V.Total).proj a
        scaleMap z ((y ⊗ₜ[R] o) ⊗ₜ[R] o) = transport (X := TopCat.of M) L (.mk p) y) →
    ∀ (b : cycles R (punctured D.V) (twist D.V R O.system) D.V.rank)
      (G : ∀ q, Coh (input i L N D O) q →ₗ[R] Coh (X := TopCat.of M) L (q+D.V.rank)),
    (∀ q, ∃ (Φ : Coh (input i L N D O) q ≃ₗ[R]
          localH R (punctured D.V) (output i L N D O) (q+D.V.rank))
        (E : localH R (punctured D.V) (output i L N D O) (q+D.V.rank) ≃ₗ[R]
          localH R (supportPair i) L (q+D.V.rank)),
        (∀ c : Z (input i L N D O) q,
          ∃ d : cycles R (punctured D.V) (output i L N D O) (q+D.V.rank),
            d.val.val = ThomIsoSpec.right D.V O R (input i L N D O) q c.val.val b.val.val ∧
            Φ (Submodule.Quotient.mk c) = Submodule.Quotient.mk d) ∧
        (∃ B : localH R (supportPair i) L (q+D.V.rank) ≃ₗ[R]
        localH R (tubePair i N A) (pullback (chartMap i N A) L) (q+D.V.rank),
      (∀ c : cycles R (supportPair i) L (q+D.V.rank),
        ∃ b : cycles R (tubePair i N A) (pullback (chartMap i N A) L) (q+D.V.rank),
          b.val.val = CupCapSpec.restrictAlong (chartMap i N A) (A := L) c.val.val ∧
          B (Submodule.Quotient.mk c) = Submodule.Quotient.mk b) ∧
      ∀ c : cycles R (punctured D.V) (output i L N D O) (q+D.V.rank),
        ∃ b : cycles R (tubePair i N A) (pullback (chartMap i N A) L) (q+D.V.rank),
          (∀ s, b.val.val s = scaleMap (vertex s 0)
            (CupCapSpec.restrictAlong j (A := output i L N D O) c.val.val s)) ∧
          B (E (Submodule.Quotient.mk c)) = Submodule.Quotient.mk b) ∧
        ∀ c (d : cycles R (supportPair i) L (q+D.V.rank)),
          E (Φ c) = Submodule.Quotient.mk d →
          ∃ t : Z (X := TopCat.of M) L (q+D.V.rank), t.val.val = d.val.val ∧
            G q c = Submodule.Quotient.mk t) →
    formula (TopCat.ofHom i) L (input i L N D O) D.V.rank G
end JointTopology.GysinLeftActionSpec
