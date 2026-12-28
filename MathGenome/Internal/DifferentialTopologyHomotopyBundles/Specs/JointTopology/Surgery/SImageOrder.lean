import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.C8_1

namespace JointTopology.Surgery.SImageOrder
open JointTopology.Whitney SmoothManifolds SmoothManifolds.ModelData
universe u v w z

/-- The weak frontier order in the introduction to Thom's second isotopy lemma.
The assignment of target strata need not be injective. -/
def ImageOrderType : Prop :=
  ∀ {m n : ℕ} {k l : ModelKind}
    {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N]
    {S : Manifold m k M} {T : Manifold n l N}
    {X : Set M} {Y : Set N} {ι : Type w} {κ : Type z}
    (src : Stratification S X ι) (tgt : Stratification T Y κ)
    (g : M → N) (star : ι → κ), Continuous g →
    (∀ i, Set.MapsTo g (src.piece i).carrier (tgt.piece (star i)).carrier) →
    ∀ a d, Incident X (src.piece a) (src.piece d) →
      star a = star d ∨ Incident Y (tgt.piece (star a)) (tgt.piece (star d))

end JointTopology.Surgery.SImageOrder
