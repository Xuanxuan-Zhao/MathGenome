import Mathlib.Logic.Equiv.List
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Analytic
import Mathlib.SetTheory.Ordinal.Rank
import Mathlib.SetTheory.Cardinal.Regular

namespace PC2D1.FND06.C02_07
open PC2D1.FND05.SequenceTrees PC2D1.FND06.Analytic
open scoped Ordinal
universe u

def child (T : FND05.SequenceTrees.Tree ℕ) (t s : Word ℕ) : Prop :=
  t ∈ T.val ∧ ∃ k : ℕ, t = s ++ [k]

noncomputable def code (T : FND05.SequenceTrees.Tree ℕ) : Word ℕ → Bool := by
  classical
  exact fun s => decide (s ∈ T.val)

open TopologicalSpace
local instance cubePolish : PolishSpace (Word ℕ → Bool) := by constructor
namespace Expected
def relation_bound : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] [StandardBorelSpace X] (R : X → X → Prop),
    standardAnalytic {p : X × X | R p.1 p.2} → ∀ h : WellFounded R,
    ∃ b : Ordinal.{u}, b < ω₁ ∧ ∀ x, (h.apply x).rank < b

def tree_bound : Prop :=
  ∀ A : Set (FND05.SequenceTrees.Tree ℕ), analytic (code '' A) → (∀ T ∈ A, body T = ∅) →
    ∃ b : Ordinal.{0}, b < ω₁ ∧ ∀ T ∈ A, ∃ h : WellFounded (child T),
      ∀ s, (h.apply s).rank < b
end Expected
end PC2D1.FND06.C02_07
