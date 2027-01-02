import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Definability
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Reflection

open JointFoundations.FND02 JointFoundations.FND02.Core Core.Omega Core.Truth Core.ClassRec
open Core.OD Codes Codes.Grid
universe u
namespace PC2D1.FND06.Hereditary
open Definability

def Expected.model : Prop :=
  ∃ rank V : Rel 0, ∀ {M : Type u} [Nonempty M] (E : M → M → Prop),
    modelsZF E → hierarchy E (rel E rank) (rel E V) ∧
    ∀ {o} (D : Machine E o) (P : Programs), Context D P →
      Core.innerModel E Core.ZF (W E D P V) ∧
      (∀ r, setIncl E r o → r ∈ W E D P V) ∧
      (∀ x ∈ W E D P V, ∃ y ∈ W E D P V, ∀ t, E t y ↔ setIncl E t x ∧ t ∈ W E D P V) ∧
      ∀ x, definedFrom E (realOD E D P V) x → realOD E D P V x
end PC2D1.FND06.Hereditary
