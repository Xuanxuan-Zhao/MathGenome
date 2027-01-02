import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.MuSemantics

namespace PC2D1.FND04.Mu

universe u

def Formula.dual : Formula → Formula
  | .atom p => .negAtom p
  | .negAtom p => .atom p
  | .bot => .top
  | .top => .bot
  | .var x => .var x
  | .conj A B => .disj A.dual B.dual
  | .disj A B => .conj A.dual B.dual
  | .box A => .dia A.dual
  | .dia A => .box A.dual
  | .mu x A => .nu x A.dual
  | .nu x A => .mu x A.dual

namespace Expected

def dualType := Formula → Formula
def dualValue : dualType := Formula.dual

def fv_dual : Prop := ∀ A : Formula, A.dual.fv = A.fv

def den_dual : Prop :=
  ∀ (M : Modal.Model.{u}) (A : Formula) (ρ τ : Env M),
    (∀ x ∈ A.fv, τ x = (ρ x)ᶜ) → den M A.dual τ = (den M A ρ)ᶜ

end Expected
end PC2D1.FND04.Mu
