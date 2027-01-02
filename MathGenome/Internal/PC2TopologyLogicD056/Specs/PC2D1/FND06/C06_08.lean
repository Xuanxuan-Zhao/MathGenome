import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.GameRules
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

namespace PC2D1.FND06.C06_08
open PC2D1.FND05.SequenceTrees (Tree body)
open GameRules (Pruned)

def Wadge {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (U : Set X) (V : Set Y) : Prop :=
  ∃ f : X → Y, Continuous f ∧ U = f ⁻¹' V

def Expected.dichotomy : Prop :=
  ∀ (S T : FND05.SequenceTrees.Tree ℕ), [] ∈ S.val → Pruned S → [] ∈ T.val → Pruned T →
    ∀ (A : Set (body S)) (B : Set (body T)),
      @MeasurableSet _ (borel (body S)) A →
      @MeasurableSet _ (borel (body T)) B →
      Wadge A B ∨ Wadge B Aᶜ

end PC2D1.FND06.C06_08
