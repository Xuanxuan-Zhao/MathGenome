import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SFlowProduct
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SRestrict

namespace JointTopology.Control
open Whitney SmoothManifolds
universe u v w z t

/-- TOP02-8.12, locally at every point and globally when the base is a coordinate box. -/
def controlledIsotopyType : Prop :=
  ∀ {n m : ℕ} {k l : ModelKind} {M : Type u} [TopologicalSpace M]
    {P : Type t} [TopologicalSpace P] {S : Manifold n k M} {X : Set M} {ι : Type v}
    (D : Stratification S X ι) (T : System.{u,v,w,z} D)
    (Q : Manifold m l P) (f : X → P), CompatibleTubeData D T Q f →
    RestrictContracts.proper f →
    LocallyProduct D Q f ∧
    (∀ p : P, ∃ U e, IsStratifiedProduct D Q f p U e ∧
      (IsEmpty (FiberAt f p) → IsEmpty (OverSet f U))) ∧
    ∀ p : P, CoordinateBox Q p Set.univ →
      ∃ e, IsStratifiedProduct D Q f p Set.univ e ∧
        (IsEmpty (FiberAt f p) → IsEmpty (OverSet f Set.univ))

end JointTopology.Control
