import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C05_09

namespace PC2D1.FND06.D03_05
open FND05.Lightface
universe u

/-- Analyticity on the displayed inputs only. For a presented space use
the empty header and the single column containing the canonical name. -/
def SigmaOn {X : Type u} {m r : ℕ} (z : Base) (a : X → Numbers m)
    (c : X → Reals r) (P : X → ℕ → Prop) : Prop :=
  ∃ S : FND05.Lightface.Relation (m+1) r, Sigma11 z S ∧
    ∀ x n, P x n ↔ S (Fin.cons n (a x)) (c x)

def PiOn {X : Type u} {m r : ℕ} (z : Base) (a : X → Numbers m)
    (c : X → Reals r) (P : X → ℕ → Prop) : Prop :=
  SigmaOn z a c (fun x n => ¬ P x n)

namespace Expected
def selection : Prop :=
  ∀ {X : Type u} {m r : ℕ} (z : Base) (a : X → Numbers m) (c : X → Reals r)
    (P : X → ℕ → Prop), PiOn z a c P →
    ∃ Q : X → ℕ → Prop, PiOn z a c Q ∧
      (∀ x n, Q x n → P x n) ∧
      (∀ x, (∃ n, P x n) → ∃! n, Q x n) ∧
      ((∀ x, ∃ n, P x n) → SigmaOn z a c Q)
end Expected
end PC2D1.FND06.D03_05
