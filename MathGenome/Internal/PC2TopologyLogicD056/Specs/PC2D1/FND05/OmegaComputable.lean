import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.OmegaIdeal
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C02_06
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.D03_03

namespace PC2D1.FND05.OmegaComputable
open FND04 TwoSort RM RMTrees Enumeration OmegaIdeal
local instance : (Arithmetic.lang []).Structure Nat := Arithmetic.standard

def REC : Set (Set ℕ) := {A | DecidableSet A}

/-- Number slot 1 is the input. The programs may use fixed number parameters. -/
def Defines [Nonempty REC] (ρ : ℕ → ℕ) (p : Formula) (A : Set ℕ) : Prop :=
  Sigma1 p ∧ ∀ (η : ℕ → REC) (i : ℕ), p.Realize REC (Function.update ρ 1 i) η ↔ i ∈ A

namespace Expected
def ideal : Prop := Ideal REC
def gap : Prop := ∀ [Nonempty REC], Models REC RCA0 ∧ ¬ Models REC WKL0

def tables : Prop := ∀ [Nonempty REC],
  (∃ (ρ : ℕ → ℕ) (p q : Formula), Defines ρ p A₀ ∧ Defines ρ q A₁ ∧
    ∃ n xs a, p = List.foldr Formula.ex a xs ∧ Delta0 a ∧ RMTables.Fresh n 1 xs a ∧
      Valid REC (RMTables.table n 1 xs a)) ∧
  (∀ k : ℕ, ∃ T ∈ REC, ∀ i < k, i ∈ T ↔ i ∈ A₀) ∧
  ¬ ∃ S ∈ REC, ∀ k : ℕ, ∀ i < k, pairN k i ∈ S ↔ i ∈ A₀
end Expected
end PC2D1.FND05.OmegaComputable
