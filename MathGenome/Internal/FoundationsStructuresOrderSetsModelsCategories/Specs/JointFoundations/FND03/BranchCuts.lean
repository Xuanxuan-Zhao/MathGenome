import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Order.PiLex

noncomputable section
open Cardinal
universe u
namespace JointFoundations.FND03.BranchCuts

abbrev Index (μ : Cardinal.{u}) := μ.ord.ToType
abbrev Node (μ : Cardinal.{u}) := Σ i : Index μ, Set.Iio i → Bool
abbrev Branch (μ : Cardinal.{u}) := Index μ → Bool

def digit (b : Bool) : Fin 3 := if b then 2 else 0

/-- The middle digit marks the end of a proper prefix. -/
def code {μ : Cardinal.{u}} : Node μ ⊕ Branch μ → Lex (Index μ → Fin 3)
  | .inl n => toLex fun j => if h : j < n.1 then digit (n.2 ⟨j,h⟩) else 1
  | .inr b => toLex fun j => digit (b j)

/-- The order on the disjoint union agrees with padded lexicographic comparison. -/
def Expected : Prop :=
  ∀ κ : Cardinal.{u}, ℵ₀ ≤ κ →
    ∃ μ : Cardinal.{u}, IsLeast {ν : Cardinal.{u} | ℵ₀ ≤ ν ∧ κ < 2 ^ ν} μ ∧
      μ ≤ κ ∧ #(Node μ) ≤ κ ∧ #(Branch μ) = 2 ^ μ ∧ κ < #(Branch μ) ∧
      ∃ ord : LinearOrder (Node μ ⊕ Branch μ),
        (∀ x y, ord.lt x y ↔ code x < code y) ∧
        ∀ b c : Branch μ, b ≠ c → ∃ n : Node μ,
          (ord.lt (.inr b) (.inl n) ∧ ord.lt (.inl n) (.inr c)) ∨
          (ord.lt (.inr c) (.inl n) ∧ ord.lt (.inl n) (.inr b))

end JointFoundations.FND03.BranchCuts
