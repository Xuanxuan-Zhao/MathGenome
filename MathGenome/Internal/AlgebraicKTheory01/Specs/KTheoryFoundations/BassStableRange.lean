import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Fin.Tuple.Basic

/-! Independent specifications for the right Bass stable range in B07. -/

namespace Specs.KTheoryFoundations.BassStableRange

universe u

def rightUnimodularType := ∀ {R : Type u} [Ring R] {m : ℕ}, (Fin m → R) → Prop

def rightUnimodularValue : rightUnimodularType.{u} :=
  fun {R} [_] {m} a => ∃ b : Fin m → R, ∑ i, a i * b i = 1

def bassStableRangeType := ∀ (R : Type u) [Ring R], ℕ → Prop

def bassStableRangeValue : bassStableRangeType.{u} :=
  fun R [_] m =>
    ∀ (a : Fin m → R) (c : R), rightUnimodularValue (Fin.snoc a c) →
      ∃ t : Fin m → R, rightUnimodularValue (fun i => a i + c * t i)

def bassStableRankType := ∀ (R : Type u) [Ring R], ℕ∞

noncomputable def bassStableRankValue : bassStableRankType.{u} :=
  fun R [_] => ⨅ m : {m : ℕ // bassStableRangeValue R m}, (m.val : ℕ∞)

def rightUnimodularSnocIff : Prop :=
  ∀ {R : Type u} [Ring R] {m : ℕ} {a : Fin m → R} {c : R},
    rightUnimodularValue (Fin.snoc a c) ↔
      ∃ (b : Fin m → R) (d : R), (∑ i, a i * b i) + c * d = 1

def bassStableRangeMono : Prop :=
  ∀ {R : Type u} [Ring R] {m n : ℕ},
    m ≤ n → bassStableRangeValue R m → bassStableRangeValue R n

def bassStableRankEqNatCastIff : Prop :=
  ∀ {R : Type u} [Ring R] {s : ℕ}, bassStableRankValue R = (s : ℕ∞) ↔
    bassStableRangeValue R s ∧ ∀ m : ℕ, bassStableRangeValue R m → s ≤ m

def bassStableRankEqTopIff : Prop :=
  ∀ {R : Type u} [Ring R],
    bassStableRankValue R = ⊤ ↔ ∀ m : ℕ, ¬ bassStableRangeValue R m

def bassStableRankLeIff : Prop :=
  ∀ {R : Type u} [Ring R] {s : ℕ},
    bassStableRankValue R ≤ (s : ℕ∞) ↔ bassStableRangeValue R s

end Specs.KTheoryFoundations.BassStableRange
