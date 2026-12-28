import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.C8_14

namespace JointTopology.Whitney
open SmoothManifolds
universe u v t

/-- Adjacent strata are distinct by incidence. Exclude chains with distinct endpoints. -/
def DepthAtMostOne {n : ℕ} {k : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : Manifold n k M} {X : Set M} {ι : Type v} (D : Stratification S X ι) : Prop :=
  ∀ i j r, i ≠ r → Incident X (D.piece i) (D.piece j) →
    Incident X (D.piece j) (D.piece r) → False

/-- The entire family of tube centers, before restriction to any box.
Only the stratification axioms are needed. -/
def depthOneCentersType : Prop :=
  ∀ {n : ℕ} {k : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : Manifold n k M} {X : Set M} {ι : Type v}
    (D : Stratification S X ι), DepthAtMostOne D →
    (∀ i, Control.Lower D i →
      IsClosed {x : X | x.val ∈ (D.piece i).carrier} ∧
      (IsClosed X → IsClosed (D.piece i).carrier)) ∧
    ∀ i j, Control.Lower D i → Control.Lower D j → i ≠ j →
      Disjoint (D.piece i).carrier (D.piece j).carrier

/-- TOP02-8.13, with the empty-fiber implication on the same coordinate box. -/
def depthOneIsotopyType : Prop :=
  ∀ {n m : ℕ} {k l : ModelKind} {M : Type u} [TopologicalSpace M]
    {P : Type t} [TopologicalSpace P] {S : Manifold n k M} {X : Set M} {ι : Type v}
    (D : Stratification S X ι), IsClosed X → IsWhitney D → DepthAtMostOne D →
    ∀ (Q : Manifold m l P), IsBoundaryless Q →
    ∀ f : M → P, IsSmooth S Q f →
    (∀ i, MapClassData.IsSubmersion (D.piece i).smooth Q (fun x => f x.val)) →
    let g : X → P := fun x => f x.val
    RestrictContracts.proper g →
    LocallyProduct D Q g ∧
    ∀ p : P, ∃ U e, IsStratifiedProduct D Q g p U e ∧
      (IsEmpty (FiberAt g p) → IsEmpty (OverSet g U))

end JointTopology.Whitney
