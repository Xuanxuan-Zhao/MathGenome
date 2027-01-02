import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.Sequents

namespace PC2D1.FND04.Extraction
open FirstOrder PC2D1.FND04.FOL Sequents
universe u v
variable {L : Language.{u,v}}

/-- At strictly positive positions, forbid disjunction (true) or existence
(false). An implication contributes only its consequent. -/
def avoids (d : Bool) : Pure L → Prop
  | .atom .. | .bot => True
  | .equal _ _ _ => False
  | .conj A B => avoids d A ∧ avoids d B
  | .disj A B => d = false ∧ avoids d A ∧ avoids d B
  | .imp _ B => avoids d B
  | .all _ A => avoids d A
  | .ex _ A => d = true ∧ avoids d A

def restricted (d : Bool) (Γ : Context L) := ∀ A ∈ Γ, avoids d A

/-- A finite disjunction with the listed instances as its leaves in order,
allowing any binary parenthesization. -/
inductive Instances (x : Nat) (A : Pure L) : List (Term L) → Pure L → Prop where
  | one (t : Term L) : Instances x A [t] (A.inst x t)
  | join {ts us C D} : Instances x A ts C → Instances x A us D →
      Instances x A (ts ++ us) (.disj C D)

namespace Expected
def disjunction : Prop := ∀ {L : Language.{u,v}} [DecidableEq (Pure L)]
    {Γ : Context L} {A B : Pure L}, restricted true Γ →
    LJ true Γ (.disj A B) → Nonempty (LJFree Γ A) ∨ Nonempty (LJFree Γ B)

def witnesses : Prop := ∀ {L : Language.{u,v}} [DecidableEq (Pure L)]
    {Γ : Context L} {x : Nat} {A : Pure L}, restricted false Γ →
    LJ true Γ (.ex x A) → ∃ ts : List (Term L), ts ≠ [] ∧
      ∃ C, Instances x A ts C ∧ Nonempty (LJFree Γ C)

def single : Prop := ∀ {L : Language.{u,v}} [DecidableEq (Pure L)]
    {Γ : Context L} {x : Nat} {A : Pure L}, restricted true Γ → restricted false Γ →
    LJ true Γ (.ex x A) → ∃ t, Nonempty (LJFree Γ (A.inst x t))

def antecedentExample : Prop := ∀ {L : Language.{u,v}} {P Q R : Pure L},
    atomic P = true → atomic Q = true → atomic R = true →
    avoids true (.imp (.disj P Q) R)
end Expected
end PC2D1.FND04.Extraction
