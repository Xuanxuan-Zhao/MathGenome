import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.Insertion

namespace PC2D1.FND04.Negative
open FirstOrder FOL Deductions
universe u v

def translate {L : Language.{u,v}} {e : Bool} : Formula L e → Formula L e
  | .atom r ts => (Formula.atom r ts).neg.neg
  | .equal h t s => (Formula.equal h t s).neg.neg
  | .bot => .bot
  | .conj A B => .conj (translate A) (translate B)
  | .imp A B => .imp (translate A) (translate B)
  | .disj A B => (Formula.disj (translate A) (translate B)).neg.neg
  | .all x A => .all x (translate A)
  | .ex x A => (Formula.ex x (translate A)).neg.neg

namespace Expected
def translationType := {L : Language.{u,v}} → {e : Bool} → Formula L e → Formula L e
def free : Prop := ∀ {L : Language.{u,v}} {e : Bool} (A : Formula L e),
  (translate A).fv = A.fv
def substitution : Prop := ∀ {L : Language.{u,v}} {e : Bool} (A : Formula L e)
  (σ : Nat → Term L), translate (A.subst σ) = (translate A).subst σ
def stability : Prop := ∀ {L : Language.{u,v}} {e : Bool} (A : Formula L e),
  Nonempty (Deduction false [] ((translate A).neg.neg.imp (translate A)))
def recovery : Prop := ∀ {L : Language.{u,v}} {e : Bool} (A : Formula L e),
  Nonempty (Deduction true [] (A.imp (translate A))) ∧
  Nonempty (Deduction true [] ((translate A).imp A))
end Expected
end PC2D1.FND04.Negative
