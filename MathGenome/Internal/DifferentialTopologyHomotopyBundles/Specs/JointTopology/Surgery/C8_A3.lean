import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SAmbientTubes

namespace JointTopology.AmbientTubes
open Whitney SmoothManifolds ModelData
universe u v t

/-- TOP02-8-A3. All identities are on ambient domains, including for tubes
of maximal strata. Rank tests the pair on each higher incident stratum. -/
def targetTubesType : Prop :=
  ∀ {n m : ℕ} {k l : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : Manifold n k M} {X : Set M} {ι : Type v} [Finite ι]
    (D : Stratification S X ι), IsClosed X → IsWhitney D →
    ∀ {P : Type t} [TopologicalSpace P] (Q : Manifold m l P), IsBoundaryless Q →
    ∀ f : M → P, IsSmooth S Q f →
    (∀ i, MapClassData.IsSubmersion (D.piece i).smooth Q (fun x => f x.val)) →
    ∃ T : FullSystem.{u,v,u,0} D, Preserves D T f ∧ ProjectionCommutes D T ∧
      RadiusCommutes D T ∧ Incidence D T ∧ Rank D T

end JointTopology.AmbientTubes
