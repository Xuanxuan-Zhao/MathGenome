import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.EffectiveSyntax

open FirstOrder FirstOrder.Language JointFoundations.FND03
namespace PC2D1.FND05.HenkinDecisions
open EffectiveSyntax
universe u v
variable {L : Language.{u,v}}

abbrev Model (T : L.Theory) := Theory.ModelType.{u,v,max u v} T

/-- Free names denote the additional constants. A single formula may be
any finite conjunction of conditions on their interpretations. -/
def Possible (T : L.Theory) (p : NamedFormula L) : Prop :=
  ∃ (M : Model T) (ρ : ℕ → M), p.Realize ρ

def ConsequenceDecidable (S : Signature L) (T : L.Theory) : Prop :=
  ∃ d : ℕ → Bool, Computable d ∧ ∀ s, d (sent S s) = true ↔ Hilbert.Proves T s

/-- Simultaneous finite realization of both positive and negative answers
gives consistency, completeness and closure under finite consequence. -/
def Completion (S : Signature L) (T : L.Theory) (d : ℕ → Bool) : Prop :=
  Computable d ∧ (∀ c, d c = true → c ∈ Set.range (form S)) ∧
  (∀ l : List (NamedFormula L), ∃ (M : Model T) (ρ : ℕ → M),
    ∀ p ∈ l, d (form S p) = true ↔ p.Realize ρ) ∧
  ∀ p : L.BoundedFormula ℕ 1, d (form S p.ex) = true →
    ∃ y, d (form S (openName y p)) = true

def decisionsSpec : Prop :=
  ∀ {L : Language.{u,v}} (S : Signature L) (T : L.Theory),
    ¬ Hilbert.Proves T ⊥ → ConsequenceDecidable S T →
    (∃ test : ℕ → Bool, Computable test ∧
      ∀ p, test (form S p) = true ↔ Possible T p) ∧
    ∃ d, Completion S T d
end PC2D1.FND05.HenkinDecisions
