import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.InternalEvaluation

open JointFoundations.FND02 JointFoundations.FND02.Core
universe u
namespace PC2D1.FND06.StageInvariant.Expected

def result : Prop :=
  ∀ {V : Type u} [Nonempty V] (E : V → V → Prop), SetTheory.models E Core.ZFC →
    ∀ {δ : TupleForm 4} {φ μ : TupleForm 6}, InternalEvaluation.Uniform E δ φ μ →
      ∀ (o t : V) {α : Type} (x : α),
        Reflection.D E (fun s => InternalEvaluation.Evaluated E o t (s x))

end PC2D1.FND06.StageInvariant.Expected
