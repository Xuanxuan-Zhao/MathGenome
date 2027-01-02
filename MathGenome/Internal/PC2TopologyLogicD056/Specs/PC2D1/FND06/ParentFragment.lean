import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.InternalEvaluation

open JointFoundations.FND02
universe u
namespace PC2D1.FND06.ParentFragment
open InternalIteration

def Expected.fragment : Prop :=
  ∀ {V : Type u} [Nonempty V] (E : V → V → Prop), SetTheory.models E Core.ZFC →
  ∀ S P : Set V, SetTheory.transitiveModel E S Core.ZFC →
    SetTheory.transitiveModel E P Core.ZFC →
  ∀ (B : PreExtender.Base S P) (p : S),
    B.r = (fun x y => E x.val y.val) →
    B.s = (fun x y => E x.val y.val) →
    B.cut.val = B.κ.val →
    (∀ x, (B.identify x).val.val = x.val.val) →
    Coding E p.val B.κ.val → Coding E p.val B.support.val →
    (∀ x y, Pair E p.val x.val.val y.val.val (B.small.pair x y).val.val) →
    (∀ x y, Pair E p.val x.val.val y.val.val (B.large.pair x y).val.val) →
    ChangeBase.Agree B → ExtenderTruth.Fragment B

end PC2D1.FND06.ParentFragment
