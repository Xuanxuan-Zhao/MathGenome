import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.InternalEvenRound
open JointFoundations.FND02 JointFoundations.FND02.Core
namespace PC2D1.FND06.InternalEvenComparison
open TypeRecords LiftData ResponseTree D01_09e1 D01_09c2 PreExtender
open InternalIteration InternalOddRound InternalEvenRound
universe u
variable {M : Type u}
def Supplier (W : World M) (P : Data M) (c o κ r w τ ρ f : M) : Prop :=
  ∃ (U : World (Carrier W P c o)) (_ne : Nonempty (Carrier W P c o)),
    (∀ x y, U.r x y ↔ W.r x.val y.val) ∧ SetTheory.models U.r Core.ZFC ∧
    ∃ E : Over U, ∃ δ K R m D d l p y z t : Carrier W P c o,
      δ.val = P.δ ∧ K.val = κ ∧ R.val = r ∧ D.val = τ ∧
      (Internal.pack U m D d).val = w ∧ Internal.Succ U l m ∧ initialSlots U l m p ∧
      E.B.κ = K ∧ E.B.support.val = ρ ∧ E.E.graph.val = f ∧
      inV U E.E.graph δ ∧ Inacc U E.B.support ∧ ExactStrength U E E.B.support ∧
      Image U E K y ∧ Image U E R z ∧ bareLower U m D d l y z ∧
      Internal.labels U l t ∧ InternalOneStep.Changed.{u,u} U E K R y z D
        (InternalRecordTests.lowerCode U l m p D d t)

def Expected.lower : Prop :=
  ∀ {M : Type u} [Nonempty M] (W : World M) (P : Data M) (A : M)
    (H : {C // Hierarchy W C}) (T L L₁ R Γ : M), assumptions W P A →
    Defined W H → listing W P T → indiscernibles W P H L L₁ →
    construction W P H T L L₁ R Γ →
    ∀ n s c a q G c' o g u₀ κ r J w τ ρ f e C b,
    Prefix W P T L R Γ n s c a q G →
    Extension W P T L Γ n s c a q G c' o g u₀ κ r →
    Switch W P c' o L J u₀ κ r w τ →
    Supplier W P c' o κ r w τ ρ f →
    aboveOmega W τ ρ → inV W f P.δ →
    Next W.r o e → InternalEvaluation.Same W.r c' C o →
    InternalEvaluation.Stable W.r P.ω c' C o →
    InternalIteration.Finite W.r P.ω C e → Bounds W P C e →
    (n = W.num 0 → b = o) → (n ≠ W.num 0 → b = a) →
    Active W.r C o b κ ρ f →
    (∃ l, TypeRecords.Domain W l ∧ W.r κ l ∧
      InternalStages.AgreeBelow W.r (InternalIteration.Domain W.r P.ω C o)
        (InternalIteration.Domain W.r P.ω C b) l) →
    InternalStages.AgreeBelow W.r (InternalIteration.Domain W.r P.ω C o)
      (InternalIteration.Domain W.r P.ω C e) ρ ∧
    ∃ K y, Map W.r P.ω C b e κ K ∧ Map W.r P.ω C b e r y ∧
      AtStage W P C e fun U _ _ =>
        ∃ l m D d k z, D.val = τ ∧ k.val = K ∧ z.val = y ∧
          (Internal.pack U m D d).val = w ∧ Internal.Succ U l m ∧ bareLower U m D d l k z

end PC2D1.FND06.InternalEvenComparison
