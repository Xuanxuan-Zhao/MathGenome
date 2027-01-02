import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.Frames
import Mathlib.Logic.Relation

namespace PC2D1.FND04.Frames
open FirstOrder Function PC2D1.FND04.FOL PC2D1.FND04.Deductions
universe u v

def NormalMinors {L : Language.{u,v}} : Frame L → Prop
  | .app q => Normal q
  | .split _ p _ q => Normal p ∧ Normal q
  | .unpack _ _ p => Normal p
  | _ => True

def NormalReduct {L : Language.{u,v}} (Γ : Context L false) (C : Pure L) (p : Tree L false) :=
  Typed false Γ p C ∧ ∃ q, Relation.ReflTransGen (Step Γ C) p q ∧ Typed false Γ q C ∧ Normal q

namespace Expected
def elimination : Prop :=
  ∀ {L : Language.{u,v}} {Γ : Context L false} {p A E C},
    Typed false Γ p A → Normal p → Fits Γ E A C → NormalMinors E →
    NormalReduct Γ C (plug E p)

def normalInsertion : Prop :=
  ∀ {L : Language.{u,v}} {Γ Θ Δ : Context L false} {p q A C i},
    Typed false Γ p C → Normal p → (i,A) ∈ Γ → Typed false Θ q A → Normal q →
    Distinct Δ → ∀ (f g : Nat → Nat),
    (∀ j B, (j,B) ∈ Γ → j ≠ i → (f j,B) ∈ Δ) →
    (∀ j B, (j,B) ∈ Θ → (g j,B) ∈ Δ) →
    ∀ b : Nat, ∃ n ≥ b, ∃ r : Nat, ∀ m ≥ r,
      NormalReduct Δ C (p.splice (update (Tree.hyp ∘ f) i
        (q.splice (Tree.hyp ∘ g) Language.Term.var m)) Language.Term.var n)
end Expected
end PC2D1.FND04.Frames
