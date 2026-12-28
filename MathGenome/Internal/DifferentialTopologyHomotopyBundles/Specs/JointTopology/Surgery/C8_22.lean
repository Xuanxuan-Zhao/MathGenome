import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.C8_19
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SProduct

namespace JointTopology.SecondIsotopy
open Whitney ControlOver AmbientTubes SmoothManifolds ModelData
universe u v r t

def statement : Prop :=
  ∀ {n m : ℕ} {k l : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    {S : Manifold n k M} {R : Manifold m l N}
    {X : Set M} {Y : Set N} {ι : Type v} {κ : Type r}
    (D : Stratification S X ι) (E : Stratification R Y κ)
    (g : M → N) (hg : Set.MapsTo g X Y) (G : Along D E (Set.MapsTo.restrict g X Y hg)),
    IsClosed X → IsClosed Y → IsWhitney D → IsWhitney E → IsSmooth S R g →
    (∀ i, MapClassData.IsSubmersion (D.piece i).smooth
      (E.piece (G.star i)).smooth (G.restr i)) →
    (∀ i j, Incident X (D.piece i) (D.piece j) →
      ∀ x : (D.piece i).carrier, ∀ c ∈ S.smoothStructure.val, x.val ∈ c.source →
        ConditionAf c (D.piece i) (D.piece j) (E.piece (G.star i)) (E.piece (G.star j))
          (G.restr i) (G.restr j) x) →
    ∀ {q : ℕ} {b : ModelKind} {P : Type t} [TopologicalSpace P]
      (Q : Manifold q b P), IsBoundaryless Q →
    ∀ f : N → P, IsSmooth R Q f →
    (∀ j, MapClassData.IsSubmersion (E.piece j).smooth Q (fun x => f x.val)) →
    (∀ K : Set Y, IsCompact K → IsCompact (Set.MapsTo.restrict g X Y hg ⁻¹' K)) →
    (∀ K : Set P, IsCompact K → IsCompact ((fun y : Y => f y.val) ⁻¹' K)) →
    LocallyProductMap D E Q (fun y => f y.val) (Set.MapsTo.restrict g X Y hg)

end JointTopology.SecondIsotopy
