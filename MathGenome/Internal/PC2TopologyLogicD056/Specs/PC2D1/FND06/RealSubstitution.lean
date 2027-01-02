import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Definability

open JointFoundations.FND02 JointFoundations.FND02.Core Core.Omega Core.Truth Core.ClassRec
open Core.OD Codes Codes.Grid
universe u
namespace PC2D1.FND06.RealSubstitution
open Definability

def Expected.substitute : Prop :=
  ∀ {M : Type u} [Nonempty M] (E : M → M → Prop) {o} (D : Machine E o)
    (P : Programs) (V : Rel 0), Context D P →
    (∃ p : TupleForm 4, ∀ x, realOD E D P V x → ∃ a b r,
      isOrdSet E a ∧ isOrdSet E b ∧ setIncl E r o ∧
      ∀ y, Core.satisfies E p ![y,a,b,r] ↔ y = x) →
    ∀ x, definedFrom E (realOD E D P V) x →
      ∃ (k : ℕ) (p : TupleForm (k+2)) (v : Fin k → M) (r : M),
        (∀ i, isOrdSet E (v i)) ∧ setIncl E r o ∧
        ∀ y, Core.satisfies E p (Fin.snoc (Fin.snoc v r) y) ↔ y = x

end PC2D1.FND06.RealSubstitution
