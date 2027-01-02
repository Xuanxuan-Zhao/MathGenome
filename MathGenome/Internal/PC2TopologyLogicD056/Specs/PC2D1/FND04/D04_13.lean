import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.CTLOps
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.MuDual
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.MuIteration
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.MuLimit

namespace PC2D1.FND04.CTL
open Paths Mu
universe u

inductive State where
  | atom (p : Modal.Atom)
  | bot
  | top
  | neg (a : State)
  | conj (a b : State)
  | disj (a b : State)
  | exX (a : State)
  | allX (a : State)
  | exU (a b : State)
  | allU (a b : State)
  | exG (a : State)
  | allG (a : State)

def State.imp (a b : State) := a.neg.disj b
def State.iff (a b : State) := (a.imp b).conj (b.imp a)

def truth (M : Modal.Model.{u}) : State → Set M.W
  | .atom p => M.val p
  | .bot => ∅
  | .top => Set.univ
  | .neg a => (truth M a)ᶜ
  | .conj a b => truth M a ∩ truth M b
  | .disj a b => truth M a ∪ truth M b
  | .exX a => SomePath M.toFrame (NextOn (truth M a))
  | .allX a => EveryPath M.toFrame (NextOn (truth M a))
  | .exU a b => SomePath M.toFrame (UntilOn (truth M a) (truth M b))
  | .allU a b => EveryPath M.toFrame (UntilOn (truth M a) (truth M b))
  | .exG a => SomePath M.toFrame (AlwaysOn (truth M a))
  | .allG a => EveryPath M.toFrame (AlwaysOn (truth M a))

def eu (x : Var) (a b : Formula) : Formula :=
  .mu x (.disj b (.conj a (.dia (.var x))))

def eg (x : Var) (a : Formula) : Formula :=
  .nu x (.conj a (.dia (.var x)))

/-- Reserve x for this level and use larger names in the operands. -/
def translate : State → Var → Formula
  | .atom p, _ => .atom p
  | .bot, _ => .bot
  | .top, _ => .top
  | .neg a, x => (translate a x).dual
  | .conj a b, x => .conj (translate a x) (translate b x)
  | .disj a b, x => .disj (translate a x) (translate b x)
  | .exX a, x => .dia (translate a x)
  | .allX a, x => .box (translate a x)
  | .exU a b, x => eu x (translate a (x+1)) (translate b (x+1))
  | .exG a, x => eg x (translate a (x+1))
  | .allU a b, x =>
    let p := (translate a (x+1)).dual
    let q := (translate b (x+1)).dual
    ((eg x q).disj (eu x q (.conj p q))).dual
  | .allG a, x => (eu x .top (translate a (x+1)).dual).dual

namespace Expected

def translation : Prop :=
  ∀ (a : State) (x : Var), (translate a x).Closed ∧
    ∀ (M : Modal.Model.{u}), Serial M.toFrame → ∀ ρ : Env M,
      den M (translate a x) ρ = truth M a

def branchingTime : Prop :=
  translation.{u} ∧ Mu.Expected.binder_iteration.{u} ∧
    Mu.Expected.mu_union.{u} ∧ MuLimit.Expected.exampleType

end Expected
end PC2D1.FND04.CTL
