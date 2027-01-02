import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.ColumnLimit

namespace PC2D1.FND05.ColumnJump
open Oracle ColumnLimit StageApprox Encodable
noncomputable section

abbrev Tables := List (Bool × List Bool)

def readTables (c i : ℕ) : Bool :=
  let row := ((decode (α := Tables) c).getD []).getD i.unpair.1 (false, [])
  row.2.getD i.unpair.2 row.1

def matchesAt (S : ℕ → Set ℕ) (e c s : ℕ) : Prop :=
  ∃ u, activeUse S s e = some u ∧
    ∀ i < u, i.unpair.1 ≤ e → bit (S s) i = readTables c i

def Expected.upper : Prop :=
  ∀ (J A : Set ℕ) (S : ℕ → Set ℕ) (m : ℕ → ℕ → ℕ),
  turingLE K J → Computable₂ m → (∀ x, x ∈ J ↔ ∃ b, ∀ s, m x s ≤ b) →
  Presentation S A → update m S → Computable₂ (activeUse S) →
  (∀ x ∉ J, ∀ y ≥ high (actual A) x, Nat.pair x y ∈ A) →
  Computable₂ readTables ∧
  turingLE {p | ∃ s, matchesAt S p.unpair.1 p.unpair.2 s} K ∧
  (∃ tables : ℕ → ℕ, functionReducible tables J ∧
    ∀ e, (∀ i : ℕ, i.unpair.1 ≤ e → readTables (tables e) i = bit A i) ∧
    (e ∈ jump A ↔ ∃ s, matchesAt S e (tables e) s) ∧
    ∀ s, matchesAt S e (tables e) s →
      activeUse S s e = some (actual A e) ∧
      ∀ t ≥ s, activeUse S t e = activeUse S s e ∧
        ∀ i < actual A e, i ∈ S t ↔ i ∈ S s) ∧
  functionReducible (actual A) J ∧ turingLE (jump A) J

end
end PC2D1.FND05.ColumnJump
