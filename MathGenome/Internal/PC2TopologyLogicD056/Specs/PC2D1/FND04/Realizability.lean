import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.HA
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.Kleene

/-! FND04 D01, Two interpretations of a proof. -/
namespace PC2D1.FND04.Realizability
open Arithmetic PairData

def value (ρ : Nat → Nat) (t : Tm []) : Nat :=
  letI := standard
  t.realize ρ

/-- Simultaneous numeral substitution for all free variables. -/
def instanceAt (ρ : Nat → Nat) (B : HA.Form []) : HA.Form [] :=
  B.subst (fun x => numeral (ρ x))

/-- The same mode is used on both sides of implication. Membership in a
partial value requires convergence and specifies the resulting index. -/
def realizes (proofMode : Bool) (ρ : Nat → Nat) (e : Nat) (B : HA.Form []) : Prop :=
  (proofMode = true → HA.HA ∅ (instanceAt ρ B)) ∧
  match B with
  | .atom r _ => Fin.elim0 r.val
  | .equal _ t u => value ρ t = value ρ u
  | .bot => False
  | .conj A C => realizes proofMode ρ (fstT e) A ∧ realizes proofMode ρ (sndT e) C
  | .disj A C =>
      (fstT e = 0 ∧ realizes proofMode ρ (sndT e) A) ∨
      (fstT e = 1 ∧ realizes proofMode ρ (sndT e) C)
  | .imp A C => ∀ d, realizes proofMode ρ d A →
      ∃ v ∈ Kleene.app e d, realizes proofMode ρ v C
  | .all x A => ∀ n, ∃ v ∈ Kleene.app e n,
      realizes proofMode (Function.update ρ x n) v A
  | .ex x A => realizes proofMode (Function.update ρ x (fstT e)) (sndT e) A
termination_by structural B

def ordinary := realizes false
def withProof := realizes true

namespace Expected
def valueType := (Nat → Nat) → Tm [] → Nat
def instanceAtType := (Nat → Nat) → HA.Form [] → HA.Form []
def realizesType := Bool → (Nat → Nat) → Nat → HA.Form [] → Prop
def relationType := (Nat → Nat) → Nat → HA.Form [] → Prop
end Expected
end PC2D1.FND04.Realizability
