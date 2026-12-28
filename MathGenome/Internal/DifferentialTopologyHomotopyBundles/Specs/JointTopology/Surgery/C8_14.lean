import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.C8_A3
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.C8_12

namespace JointTopology.Whitney
open SmoothManifolds
universe u v t

/-- Thom's first isotopy lemma, including the extension when the whole
base is a coordinate box and only finitely many strata occur. -/
def firstIsotopyType : Prop :=
  ∀ {n m : ℕ} {k l : ModelKind} {M : Type u} [TopologicalSpace M]
    {P : Type t} [TopologicalSpace P] {S : Manifold n k M} {X : Set M} {ι : Type v}
    (D : Stratification S X ι), IsClosed X → IsWhitney D →
    ∀ (Q : Manifold m l P), IsBoundaryless Q →
    ∀ f : M → P, IsSmooth S Q f →
    (∀ i, MapClassData.IsSubmersion (D.piece i).smooth Q (fun x => f x.val)) →
    let g : X → P := fun x => f x.val
    RestrictContracts.proper g →
    LocallyProduct D Q g ∧
    (∀ p : P, ∃ U e, IsStratifiedProduct D Q g p U e ∧
      (IsEmpty (FiberAt g p) → IsEmpty (OverSet g U))) ∧
    (Finite ι → ∀ p : P, CoordinateBox Q p Set.univ →
      ∃ e, IsStratifiedProduct D Q g p Set.univ e ∧
        (IsEmpty (FiberAt g p) → IsEmpty (OverSet g Set.univ)))

end JointTopology.Whitney
