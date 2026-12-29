import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GScanInvariant
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GScanCost

namespace A056.D03_04Spec
open GScan

def monotoneScan : Prop :=
  (∀ xs : List (E 2),
    let P := {p | p ∈ xs}
    (unique (sort xs)).Pairwise strictLex ∧ {p | p ∈ unique (sort xs)} = P ∧
    cyclicHull P (hull xs) ∧
    (P = ∅ → hull xs = []) ∧ (∀ a, P = {a} → hull xs = [a]) ∧
    ((∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, turn a b c = 0) → P.Nontrivial →
      ∃ a b, hull xs = [a,b] ∧ a ≠ b ∧ convexHull ℝ P = segment ℝ a b) ∧
    cost xs ≤ 37 * xs.length * Nat.clog 2 (xs.length + 1)) ∧
  ∀ (P : Set (E 2)) (n : ℕ), P.Finite → P.ncard = n →
    ∃ xs : List (E 2), xs.Nodup ∧ {p | p ∈ xs} = P ∧ cyclicHull P (hull xs) ∧
      cost xs ≤ 37 * n * Nat.clog 2 (n + 1)
end A056.D03_04Spec
