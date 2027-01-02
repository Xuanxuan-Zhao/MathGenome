import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.SmoothPD
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.LiftRealization

noncomputable section
namespace IndexGeometry.TOP08.KernelBlockSum
open SimpleMaps DeckSpec SmoothPDSpec

structure Partition {G I : Type} [Group G] {C : I → Chains G} {M : Chains G}
    (p : ∀ i, Map (C i) M) where
  idx : ∀ s, (Σ i, Fin ((C i).r s)) ≃ Fin (M.r s)
  w : ∀ s i, Fin ((C i).r s) → Transport.Weight G
  basis : ∀ s i a, (p i).app s (Pi.single a 1) =
    Transport.unit (w s i a) • Pi.single (idx s ⟨i,a⟩) 1

def SimpleSum : Prop :=
  ∀ {G I : Type} [Group G] [Fintype I] {n : ℕ}
    {C D U : I → Chains G} {M N V : Chains G}
    (p : ∀ i, Map (C i) M) (r : ∀ i, Map (D i) N),
    Partition p → Partition r →
    ∀ (E : ∀ i, Dual n (C i) (U i)) (F : Dual n M V)
      (h : ∀ i, Map (U i) (D i)), (∀ i, torsion (h i) 0) →
    ∃ f : Map V N, torsion f 0 ∧ ∀ (s t : ℤ) (e : s+t=n) j k,
      f.app t (Pi.single (F.index s t e j) 1) k =
        ∑ i, ∑ a, ∑ b, bar ((p i).app s (Pi.single a 1) j) *
          (h i).app t (Pi.single ((E i).index s t e a) 1) b *
          (r i).app t (Pi.single b 1) k

end IndexGeometry.TOP08.KernelBlockSum
