import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.InternalEvaluation

open JointFoundations.FND02
universe u
namespace PC2D1.FND06.ImageRankCut.Expected

def bound : Prop :=
  ∀ {V : Type u} [Nonempty V] (E : V → V → Prop), SetTheory.models E Core.ZFC →
    ∀ (P Q : Set V) [Nonempty P] [Nonempty Q],
    SetTheory.transitiveModel E P Core.ZFC → SetTheory.transitiveModel E Q Core.ZFC →
    ∀ j : P → Q, SetTheory.elementary (fun x y : P => E x.val y.val)
      (fun x y : Q => E x.val y.val) j →
    Reflection.Def₂ E (fun x y => ∃ z : P, z.val = x ∧ (j z).val = y) →
    ∀ v, InternalIteration.Bound E v → ∀ f : P, ¬ E f.val v →
    ∀ x : Q, E x.val v → ∃ A : P, E A.val v ∧ E x.val (j A).val

end PC2D1.FND06.ImageRankCut.Expected
