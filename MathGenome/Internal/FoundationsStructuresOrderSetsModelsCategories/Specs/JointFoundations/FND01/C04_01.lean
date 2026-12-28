import Mathlib.Data.Nat.Init

namespace JointFoundations.FND01.C04_01

def Ordinary : Prop :=
  ∀ P : ℕ → Prop, P 0 → (∀ n, P n → P (n + 1)) → ∀ n, P n

def Strong : Prop :=
  ∀ P : ℕ → Prop, (∀ n, (∀ m < n, P m) → P n) → ∀ n, P n

def LeastElement : Prop :=
  ∀ S : ℕ → Prop, (∃ n, S n) → ∃ n, S n ∧ ∀ m, S m → n ≤ m

def LeastCounterexample : Prop :=
  ∀ P : ℕ → Prop, (∃ n, ¬ P n) → ∃ n, ¬ P n ∧ ∀ m < n, P m

def inductionCycleSpec : Prop :=
  (Ordinary → Strong) ∧ (Strong → LeastElement) ∧ (LeastElement → Ordinary) ∧
  LeastCounterexample

end JointFoundations.FND01.C04_01
