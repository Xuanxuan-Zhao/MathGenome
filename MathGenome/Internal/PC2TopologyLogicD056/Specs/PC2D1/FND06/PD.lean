import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Projective
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.GameRules

namespace PC2D1.FND06
open FND05.SequenceTrees (Baire body)
open GameRules

/-- I's payoff on the full tree of finite sequences of naturals. -/
def integerGame (A : Set Baire) : Game ℕ where
  tree := ⟨Set.univ, fun _ _ _ _ => Set.mem_univ _⟩
  root := Set.mem_univ _
  pruned := fun _ _ => ⟨0, Set.mem_univ _⟩
  payoff := A
  legal := fun _ _ _ => Set.mem_univ _

/-- Boldface projective determinacy (D01-08, D01-09). -/
def PD : Prop :=
  ∀ A : Set Baire, Projective.projective A → Determined (integerGame A)

namespace PD
universe u v w z

/-- Quantifier pattern for interpretation in a model. Use its positive levels,
sets of reals, integer trees and reals as the four domains, with the interpreted
boldface classes, full-tree strategy test, branch relation and membership.
This keeps even the universal test of runs inside the interpretation. -/
def interpreted {Level : Type u} {Payoff : Type v} {Tree : Type w} {Run : Type z}
    (sigma pi : Level → Payoff → Prop) (strategy : Player → Tree → Prop)
    (branch : Tree → Run → Prop) (mem : Run → Payoff → Prop) : Prop :=
  ∀ A : Payoff, (∃ n : Level, sigma n A ∨ pi n A) →
    ∃ P S, strategy P S ∧ ∀ x, branch S x →
      match P with
      | .I => mem x A
      | .II => ¬ mem x A

namespace Expected
def integerGameType := Set Baire → Game ℕ
def PDType := Prop
def interpretedType :=
  {Level : Type u} → {Payoff : Type v} → {Tree : Type w} → {Run : Type z} →
  (Level → Payoff → Prop) → (Level → Payoff → Prop) → (Player → Tree → Prop) →
  (Tree → Run → Prop) → (Run → Payoff → Prop) → Prop

/-- Strategy legality depends only on the full tree, so use the empty payoff. -/
def interpreted_iff : Prop :=
  interpreted (Projective.sigma (X := Baire)) Projective.pi
    (Strategy (integerGame ∅)) (fun S x => x ∈ body S) (fun x A => x ∈ A) ↔ PD
end Expected
end PD
end PC2D1.FND06
