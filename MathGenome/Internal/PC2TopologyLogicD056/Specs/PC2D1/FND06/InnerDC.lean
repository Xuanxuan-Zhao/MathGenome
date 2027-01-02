import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Hereditary

open JointFoundations.FND02 JointFoundations.FND02.Core Core.Omega Core.Truth Core.ClassRec
open Core.OD Codes Codes.Grid
universe u
namespace PC2D1.FND06.InnerDC
open Definability

/-- In the ambient ZFC extension the hereditary class has the same reals
and satisfies ZF with dependent choice, including prescribed starts. -/
def Expected.model : Prop :=
  ∃ rank V : Rel 0, ∀ {M : Type u} [Nonempty M] (E : M → M → Prop),
    SetTheory.models E Core.ZFC → hierarchy E (rel E rank) (rel E V) ∧
    ∀ {o} (D : Machine E o) (P : Programs), Context D P →
      Core.innerModel E SetTheory.ZFDC (W E D P V) ∧
      ∀ r, setIncl E r o → r ∈ W E D P V
end PC2D1.FND06.InnerDC
