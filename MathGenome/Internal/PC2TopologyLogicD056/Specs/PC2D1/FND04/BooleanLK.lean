import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.Sequents

namespace PC2D1.FND04.BooleanLK
open FirstOrder FOL Sequents
universe u v
variable {L : Language.{u,v}}

def QF : Pure L → Prop
  | .atom .. | .bot => True
  | .equal h .. => nomatch h
  | .conj A B | .disj A B | .imp A B => QF A ∧ QF B
  | .all .. | .ex .. => False

/-- Only values at syntactic atoms are consulted. Quantifier cases are
dummy values outside the quantifier-free fragment. -/
def Holds (w : Pure L → Bool) : Pure L → Prop
  | .atom r ts => w (.atom r ts) = true
  | .equal h .. => nomatch h
  | .bot => False
  | .conj A B => Holds w A ∧ Holds w B
  | .disj A B => Holds w A ∨ Holds w B
  | .imp A B => Holds w A → Holds w B
  | .all .. | .ex .. => False

def Valid (Γ Δ : Context L) : Prop :=
  ∀ w : Pure L → Bool, (∀ A ∈ Γ, Holds w A) → ∃ B ∈ Δ, Holds w B

def Expected.derivable_iff_valid : Prop :=
  ∀ {L : Language.{u,v}} [DecidableEq (Pure L)] (Γ Δ : Context L),
    (∀ A ∈ Γ, QF A) → (∀ B ∈ Δ, QF B) → (Nonempty (LKFree Γ Δ) ↔ Valid Γ Δ)

end PC2D1.FND04.BooleanLK
