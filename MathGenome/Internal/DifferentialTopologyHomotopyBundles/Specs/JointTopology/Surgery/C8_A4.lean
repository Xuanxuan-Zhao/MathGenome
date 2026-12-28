import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.C8_19

namespace JointTopology.SourceTubes
open Whitney ControlOver AmbientTubes SmoothManifolds ModelData
universe u v r b t

def statement : Prop :=
  ∀ {n m : ℕ} {k l : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    {S : Manifold n k M} {R : Manifold m l N}
    {X : Set M} {Y : Set N} {ι : Type v} {κ : Type r} [Finite ι] [Finite κ]
    (D : Stratification S X ι) (E : Stratification R Y κ)
    (g : M → N) (hg : Set.MapsTo g X Y) (G : Along D E (Set.MapsTo.restrict g X Y hg)),
    IsClosed X → IsClosed Y → IsWhitney D → IsWhitney E → IsSmooth S R g →
    (∀ i, MapClassData.IsSubmersion (D.piece i).smooth
      (E.piece (G.star i)).smooth (G.restr i)) →
    (∀ i j, Incident X (D.piece i) (D.piece j) →
      ∀ x : (D.piece i).carrier, ∀ c ∈ S.smoothStructure.val, x.val ∈ c.source →
        ConditionAf c (D.piece i) (D.piece j) (E.piece (G.star i)) (E.piece (G.star j))
          (G.restr i) (G.restr j) x) →
    ∀ T : FullSystem.{u,r,b,t} E, ProjectionCommutes E T →
    ∃ U : FullSystem.{u,v,u,0} D,
      (∀ i, Set.MapsTo g (allTubes D U i).tube.domain
        (allTubes E T (G.star i)).tube.domain) ∧
      AmbientCompatibleOver D E U T g hg G ∧ CompatibleOver D E U T G

end JointTopology.SourceTubes
