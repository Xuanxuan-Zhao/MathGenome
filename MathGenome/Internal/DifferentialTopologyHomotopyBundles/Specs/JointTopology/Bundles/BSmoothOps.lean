import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BSmoothPrincipal
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BAssociated
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.VCompare
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.AssociatedBundle

namespace JointTopology.Bundles.SmoothOps.Expected
open Specs.Geo0702.Core.Principal Specs.Geo0702.Core.AssociatedBundle
open SmoothManifolds.ModelData
universe u

def pull : Prop :=
  ∀ {M N P G : Type u} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]
    [TopologicalSpace G] [Group G] {n m d : ℕ} {S : Manifold n .euclidean M}
    {L : Manifold d .euclidean G} {H : LieStructure L}
    (D : SmoothPrincipalBundle S L H P) (T : Manifold m .euclidean N)
    (f : C(N,M)), IsSmooth T S f → Nonempty (SmoothPrincipalPullback D T f f.continuous)

def associated : Prop :=
  ∀ {M P G F : Type u} [TopologicalSpace M] [TopologicalSpace P] [TopologicalSpace G]
    [Group G] [TopologicalSpace F] {n d r : ℕ} {S : Manifold n .euclidean M}
    {L : Manifold d .euclidean G} {H : LieStructure L} {T : Manifold r .euclidean F}
    (D : SmoothPrincipalBundle S L H P) (R : SmoothRepresentation L T),
    Nonempty (SmoothAssociatedBundle D R)

def realBundle : Prop := smoothRealType.{u}
def complexBundle : Prop := smoothComplexType.{u}

/-- In any realization the coordinates of the same quotient point change by ρ(g_ji). -/
def coordinates : Prop :=
  ∀ {𝕜 : Type} [NontriviallyNormedField 𝕜] {M P G F : Type u} [TopologicalSpace M]
    [TopologicalSpace P] [TopologicalSpace G] [Group G] [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] [NormedSpace ℝ F] {n r : ℕ} {S : Manifold n .euclidean M}
    (B : PrincipalBundle G M P) (R : Representation 𝕜 G F) (e : F ≃L[ℝ] Euclidean r)
    (A : SmoothRealization B R S e),
    letI := A.addCommGroup
    letI := A.module
    letI := A.topology
    ∀ (i j : ChartIndex B) (x : M) (hi : x ∈ i.val.baseSet) (hj : x ∈ j.val.baseSet) (v : F),
      (A.bundle.trivialization j ⟨x, (A.bundle.trivialization i).symm x (e v)⟩).2 =
        e (R.linear (j.val.transition i.val ⟨x,hj,hi⟩) v)

def adjoint : Prop :=
  ∀ {M P G : Type u} [TopologicalSpace M] [TopologicalSpace P] [TopologicalSpace G]
    [Group G] {n d : ℕ} {S : Manifold n .euclidean M}
    {L : Manifold d .euclidean G} {H : LieStructure L} (D : SmoothPrincipalBundle S L H P),
    ∃ (F : Type u) (_ : NormedAddCommGroup F) (_ : NormedSpace ℝ F)
      (a : LieFiber L ≃ₗ[ℝ] F) (e : F ≃L[ℝ] Euclidean d) (R : Representation ℝ G F),
      (∀ g v, R.linear g (a v) = a (Ad L H g v)) ∧
      (∃ T, StandardModel T ∧ SmoothAction L T e R) ∧
      Nonempty (SmoothRealization D.toPrincipalBundle R S e)
end JointTopology.Bundles.SmoothOps.Expected
