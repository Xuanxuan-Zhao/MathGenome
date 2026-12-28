import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C2_6

noncomputable section
namespace JointTopology.GysinTubeEquality
open CategoryTheory EmbeddingSpec ThomClassSpec ThomSpec LocalSystems BundleOrientationSpec
  BOrientationSpec SmoothManifolds ModelData AtlasData BundleOperationsData AbstractTubularData
  BundleMetricData TubeContracts Set
attribute [local instance] normalTopology
universe u v w
set_option backward.isDefEq.respectTransparency false

def uniqueType : Prop :=
  ∀ {m n : ℕ} {P M : Type w} [TopologicalSpace P] [TopologicalSpace M]
    {T : Manifold m .euclidean P} {S : Manifold n .euclidean M} (i : C(P,M)),
    IsSmoothEmbedding T S i → IsClosed (range i) →
    ∀ (N : NormalBundle T S i) (D : Comparison.Presentation (normalBundle N)),
    0 < D.V.rank → ∀ (O : Orientation D.V) (R : Type u) [CommRing R]
      (L : System.{u,v} R M) (_ : SmoothFiberMetric (normalBundle N))
      (A A' : TubularNeighborhood N), NormalCompatible N A → NormalCompatible N A' →
    ∀ (k : ℕ) (j : (tubePair i N A).space ⟶ (punctured D.V).space)
      (j' : (tubePair i N A').space ⟶ (punctured D.V).space)
      (E E' : localH R (punctured D.V) (output i L N D O) k ≃ₗ[R]
        localH R (supportPair i) L k),
      (∀ z : A.domain, j z = ⟨z.val.proj, D.e z.val.proj z.val.snd⟩) →
      (∀ z : A'.domain, j' z = ⟨z.val.proj, D.e z.val.proj z.val.snd⟩) →
      matching i L N D O A j k E → matching i L N D O A' j' k E' → E = E'

end JointTopology.GysinTubeEquality
