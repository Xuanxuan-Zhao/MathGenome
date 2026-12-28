import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.C8_1
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.STubeShrink

namespace JointTopology.Whitney
open SmoothManifolds ModelData BundleData BundleMetricData Bundle TubeData
universe u v w z

/-- TOP02-8-A1. The index subset selects the centers with tubes.
The ambient closure inclusion is closedness off the lower frontier. -/
def tubeBuffersSpec : Prop :=
  ∀ {n : ℕ} {k : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : Manifold n k M} {X : Set M} {ι : Type v} [Finite ι]
    (D : Stratification S X ι), IsClosed X →
    ∀ (J : Set ι) (r : J → ℕ) (I : J → Type w)
      (E : ∀ i : J, (D.piece i).carrier → Type z)
      [∀ i x, AddCommGroup (E i x)] [∀ i x, Module ℝ (E i x)]
      [∀ i, TopologicalSpace (TotalSpace (Euclidean (r i)) (E i))]
      (B : ∀ i : J, SmoothVectorBundle (D.piece i).smooth (r i) (I i) (E i))
      (g : ∀ i, SmoothFiberMetric (B i))
      (t : ∀ i : J, Tube (D.piece i).smooth S Subtype.val (g i))
      (V : J → Set M), (∀ i, IsOpen (V i)) → (∀ i : J, (D.piece i).carrier ⊆ V i) →
    ∃ (q : ∀ i : J, Tube (D.piece i).smooth S Subtype.val (g i)) (C : J → Set M),
      (∀ i, (q i).domain ⊆ V i ∧ (q i).domain ⊆ (t i).domain ∧
        (∀ (y : (q i).domain) (h : y.val ∈ (t i).domain),
          ((q i).chart.symm y).val = ((t i).chart.symm ⟨y.val,h⟩).val) ∧
        (D.piece i).carrier ⊆ interior (C i) ∧ C i ⊆ (q i).domain ∧
        Disjoint (C i) (closure (D.piece i).carrier \ (D.piece i).carrier) ∧
        closure (C i) \ (closure (D.piece i).carrier \ (D.piece i).carrier) ⊆ C i ∧
        ∀ j : ι, i.val ≠ j → ¬ Incident X (D.piece i) (D.piece j) →
          Disjoint (q i).domain (D.piece j).carrier) ∧
      (∀ i j : J, i ≠ j → ¬ Incident X (D.piece i) (D.piece j) →
        ¬ Incident X (D.piece j) (D.piece i) →
        Disjoint (q i).domain (q j).domain ∧ Disjoint (C i) (C j)) ∧
      ∀ i j : J, Incident X (D.piece i) (D.piece j) →
        ∀ y : (q j).domain, y.val ∈ C i ∩ C j → ((q j).pi y).val ∈ (q i).domain

end JointTopology.Whitney
