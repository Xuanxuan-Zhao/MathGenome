import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Spaces
import Mathlib.Topology.MetricSpace.CantorScheme

namespace PC2D1.FND06.WitnessCantor.Expected
open PC2D1.FND05.SequenceTrees Set TopologicalSpace
open scoped ENNReal
universe u v

def split_open : Prop :=
  ∀ {Y : Type u} {X : Type v} [MetricSpace Y] [SecondCountableTopology Y]
    [TopologicalSpace X] [T2Space X] (p : Y → X), Continuous p →
    ∀ U : Set Y, IsOpen U → ¬ (p '' U).Countable →
    ∀ ε : ℝ≥0∞, 0 < ε →
    ∃ V : Bool → Set Y, (∀ b, IsOpen (V b) ∧ ¬ (p '' V b).Countable ∧
      closure (V b) ⊆ U ∧ Metric.ediam (V b) ≤ ε) ∧
      ∃ W : Bool → Set X, (∀ b, IsOpen (W b) ∧ p '' closure (V b) ⊆ W b) ∧
        Disjoint (W false) (W true)

def branch_map : Prop :=
  ∀ {Y : Type u} {X : Type v} [MetricSpace Y] [CompleteSpace Y]
    (p : Y → X) (D : List Bool → Set Y), CantorScheme.ClosureAntitone D →
    CantorScheme.VanishingDiam D → (∀ l, (D l).Nonempty) →
    CantorScheme.Disjoint (fun l => p '' D l) →
    ∃ f : Cantor → Y, Continuous f ∧ Function.Injective (p ∘ f) ∧
      ∀ x n, f x ∈ D (PiNat.res x n)

def exists_witness : Prop :=
  ∀ {X : Type u} {Z : Type v} [TopologicalSpace X] [PolishSpace X]
    [TopologicalSpace Z] [PolishSpace Z] (F : Set (X × Z)), IsClosed F →
    ¬ (Prod.fst '' F).Countable →
    ∃ f : Cantor → F, Continuous f ∧ Function.Injective (fun x => (f x).val.1)

end PC2D1.FND06.WitnessCantor.Expected
