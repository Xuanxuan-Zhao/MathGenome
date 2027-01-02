import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.D01_01
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.D01_02

namespace PC2D1.FND04.InductionRealizers
open Arithmetic Realizability PairData Programs Kleene

def premise (x : Nat) (A : HA.Form []) : HA.Form [] :=
  .conj (A.inst x zero) (.all x (.imp A (A.inst x (succ (.var x)))))

namespace Expected

def reflexivity : Prop :=
  ∀ (t : Tm []) p ρ, realizes p ρ 0 (.equal rfl t t)

def inductionProgram : Prop :=
  ∃ e : Nat, ∀ (x : Nat) (A : HA.Form []) p ρ,
    realizes p ρ e (.imp (premise x A) (.all x A)) ∧
    ∀ d, realizes p ρ d (premise x A) →
      ∃ f ∈ app e d, realizes p ρ f (.all x A) ∧
        ∀ n, app f n = run (sndT d) (fstT d) n ∧
          ∃ v ∈ run (sndT d) (fstT d) n, realizes p (Function.update ρ x n) v A

def axioms : Prop :=
  ∀ B ∈ HA.axioms [], ∃ e, ∀ p ρ, realizes p ρ e B

end Expected
end PC2D1.FND04.InductionRealizers
