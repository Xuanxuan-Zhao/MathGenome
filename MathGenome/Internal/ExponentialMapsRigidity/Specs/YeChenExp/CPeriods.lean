import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CPuzzleDef

namespace Specs.YeChenExp.CPeriods

open CPuzzleDef Exp

def leastPeriods_nested_type : Prop :=
  ∀ {c : ℂ} {Γ : Set ℂ} {n : ℕ}, PuzzleBoundary c Γ →
    1 ≤ n → CentralPrefix c Γ (n - 1) →
    (∀ k, 1 ≤ k → k ≤ n → leastPeriod c Γ k ≤ leastPeriod c Γ n) ∧
    (a c n ∈ Γ → leastPeriod c Γ n = n)

def leastPeriod_jump_type : Prop :=
  ∀ {c : ℂ} {Γ : Set ℂ} {n : ℕ}, PuzzleBoundary c Γ →
    2 ≤ n → CentralPrefix c Γ (n - 1) →
    leastPeriod c Γ (n - 1) < leastPeriod c Γ n →
    n < leastPeriod c Γ (n - 1) + leastPeriod c Γ n

def leastPeriod_dvd_type : Prop :=
  ∀ {c : ℂ} {Γ : Set ℂ} {n s : ℕ}, PuzzleBoundary c Γ →
    1 ≤ n → CentralPrefix c Γ (n - 1) →
    PuzzlePeriod c Γ n s → s + leastPeriod c Γ n ≤ n + 1 →
    leastPeriod c Γ n ∣ s

end Specs.YeChenExp.CPeriods
