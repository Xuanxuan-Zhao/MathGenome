import Mathlib.SetTheory.Ordinal.Basic
import Mathlib.Data.Finset.Card

open Cardinal Order
universe u

namespace JointFoundations.FND03

/-- Finite beth iteration with starting cardinal κ. -/
abbrev finiteBeth (κ : Cardinal.{u}) (n : ℕ) : Cardinal.{u} :=
  (fun c : Cardinal.{u} => 2 ^ c)^[n] κ

/-- The ordinal points strictly below the successor cardinal of c. -/
abbrev points (c : Cardinal.{u}) := (succ c).ord.ToType

def EndHomogeneousSpec : Prop :=
  ∀ (κ : Cardinal.{u}), ℵ₀ ≤ κ → ∀ (r : ℕ), 1 < r →
  ∀ (C : Type u), #C ≤ κ →
  let ν := finiteBeth κ (r - 2)
  let X := points (2 ^ ν)
  ∀ f : {s : Finset X // s.card = r} → C,
    ∃ (b : X) (a : points ν → X), StrictMono a ∧ (∀ i, a i < b) ∧
      ∀ (i : points ν) (s : Finset X), s.card = r - 1 →
        (∀ x ∈ s, ∃ j < i, a j = x) →
        ∃ (ha : (insert (a i) s).card = r) (hb : (insert b s).card = r),
          f ⟨insert (a i) s, ha⟩ = f ⟨insert b s, hb⟩

end JointFoundations.FND03
