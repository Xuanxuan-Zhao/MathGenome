import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.OmegaIdeal

namespace PC2D1.FND05.D03
open FND04 TwoSort RM RMTrees OmegaIdeal
local instance : (Arithmetic.lang []).Structure Nat := Arithmetic.standard

/-- The two proper inclusions are given by implications and separating models. -/
def Expected.standardNumberModels : Prop :=
  (∀ (I : Set (Set ℕ)) [Nonempty I], Models I RCA0 ↔ Ideal I) ∧
  (∀ (I : Set (Set ℕ)) [Nonempty I], Ideal I →
    ((Models I WKL0 ↔ Paths I) ∧ (Models I ACA0 ↔ JumpClosed I))) ∧
  (∀ (I : Set (Set ℕ)) [Nonempty I], Models I WKL0 → Models I RCA0) ∧
  (∃ (I : Set (Set ℕ)) (inst : Nonempty I), Models I RCA0 ∧ ¬ Models I WKL0) ∧
  (∀ (I : Set (Set ℕ)) [Nonempty I], Models I ACA0 → Models I WKL0) ∧
  (∃ (I : Set (Set ℕ)) (inst : Nonempty I), Models I WKL0 ∧ ¬ Models I ACA0)
end PC2D1.FND05.D03
