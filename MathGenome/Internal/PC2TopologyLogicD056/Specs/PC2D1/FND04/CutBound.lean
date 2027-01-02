import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.OneCut
import Mathlib.Computability.Partrec

namespace PC2D1.FND04.CutBound.Expected
open OneCut
universe u v

def equations : Prop :=
  (∀ s, budget 0 s = s + 1) ∧ (∀ r, budget (r+1) 0 = 1) ∧
  ∀ r s, let t := budget (r+1) s + s + 2
         budget (r+1) (s+1) = t + budget r (t + budget r (2*t))

def recursive : Prop := Computable₂ budget

def heightStrict : Prop := ∀ r, StrictMono (budget r)

def rankMono : Prop := ∀ s, Monotone (fun r => budget r s)

/-- First combine two premises of height at most t, then combine the
result with a third premise of height at most t, in either order. -/
def twoCuts : Prop := ∀ r s, let t := budget (r+1) s + s + 2
  ∀ a b c, a ≤ t → b ≤ t → c ≤ t →
    budget r (a+b) ≤ budget r (2*t) ∧
    budget r (c + budget r (a+b)) ≤ budget r (t + budget r (2*t)) ∧
    budget r (t + budget r (2*t)) ≤ budget (r+1) (s+1)

def cutK : Prop := OneCut.Expected.cutK.{u,v}
def cutJ : Prop := OneCut.Expected.cutJ.{u,v}

end PC2D1.FND04.CutBound.Expected
