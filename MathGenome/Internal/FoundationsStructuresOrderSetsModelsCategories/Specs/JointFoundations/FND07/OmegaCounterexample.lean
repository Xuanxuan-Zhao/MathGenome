import Mathlib.Order.Lattice.Nat
import Mathlib.Logic.Function.Iterate

namespace JointFoundations.FND07.OmegaCounterexample

/-- The complete chain of order type ω + 2. -/
abbrev Chain := WithTop (WithTop ℕ)

def finite (n : ℕ) : Chain := ↑(n : WithTop ℕ)

def omegaPoint : Chain := ↑(⊤ : WithTop ℕ)

def step : Chain → Chain :=
  WithTop.recTopCoe ⊤ (WithTop.recTopCoe ⊤ (fun n => finite (n + 1)))

def expected : Prop :=
  sInf (∅ : Set Chain) = ⊤ ∧ sSup (∅ : Set Chain) = finite 0 ∧
  (∀ n, finite n < omegaPoint) ∧ omegaPoint < ⊤ ∧
  Monotone step ∧ (∀ x, step x = x ↔ x = ⊤) ∧
  (∀ n : ℕ, step^[n] ⊥ = finite n) ∧
  (⨆ n : ℕ, step^[n] ⊥) = omegaPoint ∧
  step omegaPoint = ⊤ ∧ step (⨆ n : ℕ, step^[n] ⊥) ≠ (⨆ n : ℕ, step^[n] ⊥)

end JointFoundations.FND07.OmegaCounterexample
