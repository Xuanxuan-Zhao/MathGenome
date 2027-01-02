import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Definability

open JointFoundations.FND02
open JointFoundations.FND02.Core Core.Omega Core.Truth Core.ClassRec Codes Codes.Grid
open Core.OD
universe u
namespace PC2D1.FND06.RealDecoder
open Definability

def Expected.decode : Prop :=
  ∀ {M : Type u} [Nonempty M] {E : M → M → Prop} {o : M}
    {D : Machine E o} {P : Programs} {V : Rel 0} {T : M → M → Prop},
    Context D P → hierarchy E T (rel E V) →
    ∃ p : TupleForm 4, ∀ x, realOD E D P V x →
      ∃ a b r, isOrdSet E a ∧ isOrdSet E b ∧ setIncl E r o ∧
        ∀ y, Core.satisfies E p ![y,a,b,r] ↔ y = x

end PC2D1.FND06.RealDecoder
