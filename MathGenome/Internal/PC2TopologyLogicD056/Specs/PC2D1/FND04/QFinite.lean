import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.Arithmetic

namespace PC2D1.FND04.QFinite
open Arithmetic HilbertSyntax

/-- Disjunction of the first n numeral equations, with false empty case. -/
def segment (x : Nat) : Nat → Fm []
  | 0 => (.equal (.var x) (.var x) : Fm []).neg
  | n+1 => (segment x n).disj (.equal (.var x) (numeral n))

def tailCase (x z m : Nat) : Fm [] :=
  .ex z (.equal (.var x) (succ^[m] (.var z)))

namespace Expected
def casesQ : Prop := ∀ x z m : Nat, z ≠ x →
  Derives (Q []) ((segment x m).disj (tailCase x z m)) ∧
  Derives (Q []) ((tailCase x z m).imp (le (numeral m) (.var x)))

def boundsQ : Prop := ∀ x m : Nat,
  Derives (Q []) ((le (.var x) (numeral m)).imp (segment x (m+1))) ∧
  Derives (Q []) ((segment x (m+1)).imp (le (.var x) (numeral m))) ∧
  Derives (Q []) ((lt (.var x) (numeral m)).imp (segment x m)) ∧
  Derives (Q []) ((segment x m).imp (lt (.var x) (numeral m)))

def decideQ : Prop := ∀ (a : Fm []), Delta0 a → ∀ ρ : Nat → Nat,
  (TrueInNat a ρ → Derives (Q []) (a.subst (numeral ∘ ρ))) ∧
  (¬ TrueInNat a ρ → Derives (Q []) (a.subst (numeral ∘ ρ)).neg)
end Expected
end PC2D1.FND04.QFinite
