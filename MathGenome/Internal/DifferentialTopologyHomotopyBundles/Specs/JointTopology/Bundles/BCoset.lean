import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BLieAtlas
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BPrincipal
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C04.CosetPrincipal

open scoped Manifold ContDiff
open SmoothManifolds.ModelData GeoEleven.GenomeAtlas
open Specs.Geo0702.Core.Principal

namespace JointTopology.Bundles.BCoset
universe u

/-- TOP-06 C03. Work with the actual space of left cosets. The two chart
comparisons tie smoothness to the given group and the resulting quotient atlas. -/
def cosetBundleType : Prop :=
  ∀ {n : ℕ} {G : Type u} [TopologicalSpace G] [Group G]
    (S : Manifold n .euclidean G), LieStructure S →
    ∀ H : Subgroup G, IsClosed (H : Set G) →
    T2Space (G ⧸ H) ∧ SecondCountableTopology (G ⧸ H) ∧
    (∃ P : PrincipalBundle H (G ⧸ H) G,
      P.proj = QuotientGroup.mk ∧ ∀ g h, P.action.act g h = g * h.val) ∧
    ∃ (B : Submodule ℝ (Euclidean n)) (c : ChartedSpace (Euclidean n) G)
      (d : ChartedSpace B (G ⧸ H))
      (a : B ≃L[ℝ] Euclidean (Module.finrank ℝ B))
      (Q : Manifold (Module.finrank ℝ B) .euclidean (G ⧸ H)),
      letI := c
      letI := d
      let I := 𝓘(ℝ, Euclidean n)
      let J := 𝓘(ℝ, B)
      let π : G → G ⧸ H := QuotientGroup.mk
      IsManifold I ∞ G ∧ Matches (ContinuousLinearEquiv.refl ℝ (Euclidean n)) S ∧
      IsManifold J ∞ (G ⧸ H) ∧ Matches a Q ∧
      GeoEleven.SmoothSubmersion I J π ∧
      ContMDiff (I.prod J) J ∞ (fun z : G × (G ⧸ H) => z.1 • z.2) ∧
      ∀ x : G ⧸ H, ∃ (U : Set (G ⧸ H)) (s : (G ⧸ H) → G),
        IsOpen U ∧ x ∈ U ∧ ContinuousOn s U ∧ ContMDiffOn J I ∞ s U ∧
        ∀ y ∈ U, π (s y) = y

end JointTopology.Bundles.BCoset
