import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.OracleRuns
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.Enumeration

namespace PC2D1.FND05.StageApprox
open Oracle Enumeration

/-- Uniform membership suffices even without a computable bound on the elements. -/
def Presentation (S : ℕ → Set ℕ) (A : Set ℕ) : Prop :=
  Computable₂ (fun s i => bit (S s) i) ∧ (∀ s, (S s).Finite) ∧
  Monotone S ∧ A = ⋃ s, S s

def Seen (B : Set ℕ) (e x s y u : ℕ) : Prop :=
  phiStage e B x s = some y ∧ use (stage e (full B) x s).log = u

namespace Expected

def enumerableUnion : Prop := ∀ S A, Presentation S A → CE A

def settles : Prop := ∀ S A, Presentation S A → ∀ u : ℕ,
  ∃ n : ℕ, ∀ s ≥ n, ∀ i < u, (i ∈ S s ↔ i ∈ A)

def eventual : Prop := ∀ S A, Presentation S A → ∀ e x y, y ∈ phi e A x →
  ∃ u, u ∈ runUse e (full A) x ∧ ∃ n : ℕ, ∀ s ≥ n, Seen (S s) e x s y u

def restraint : Prop := ∀ S A, Presentation S A → ∀ s r : ℕ,
  (∀ t ≥ s, ∀ i < r, i ∈ S t → i ∈ S s) →
  ∀ e x y u, Seen (S s) e x s y u → u ≤ r →
    (∀ t ≥ s, Seen (S t) e x t y u) ∧
    Seen A e x s y u ∧ y ∈ phi e A x ∧ u ∈ runUse e (full A) x

end Expected
end PC2D1.FND05.StageApprox
