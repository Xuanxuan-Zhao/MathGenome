import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SOverLiftStep

namespace JointTopology.OverStep
open Whitney Control ControlOver AmbientTubes DifferentRank SourceRank SmoothManifolds
  ModelData FiniteRegularityData BundleData Set Filter Topology
noncomputable section
universe u v w z a b c d
def overLiftType : Prop :=
  ∀ {n m : ℕ} {k l : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N]
    {S : Manifold n k M} {R : Manifold m l N}
    {X : Set M} {Y : Set N} {ι : Type w} {κ : Type z} [Finite ι] [Finite κ]
    (D : Stratification S X ι) (E : Stratification R Y κ)
    (f : M → N) (hf : MapsTo f X Y) (G : Along D E (MapsTo.restrict f X Y hf))
    (U : FullSystem.{u,w,a,b} D) (T : FullSystem.{v,z,c,d} E),
    Continuous f → IsWhitney D → CompatibleOver D E U T G →
    (∀ i, MapClassData.IsSubmersion (D.piece i).smooth (E.piece (G.star i)).smooth (G.restr i)) →
    (∀ i j, Incident X (D.piece i) (D.piece j) →
      ∀ x : (D.piece i).carrier, ∀ e ∈ S.smoothStructure.val, x.val ∈ e.source →
      ConditionAf e (D.piece i) (D.piece j) (E.piece (G.star i)) (E.piece (G.star j))
        (G.restr i) (G.restr j) x) →
    ∀ ξ : Fields E, Controlled E (toControl E T) ξ →
      ∃ η : Fields D, ControlledOver D E U T G η ξ

end
end JointTopology.OverStep
