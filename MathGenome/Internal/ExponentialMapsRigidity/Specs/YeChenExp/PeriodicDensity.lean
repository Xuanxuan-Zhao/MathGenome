import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Julia
import Mathlib.Data.Finset.Card

open Set

namespace Specs.YeChenExp.PeriodicDensity

/-- The closure of all points with a positive repelling return is the Julia set. -/
def repelling_periodic_dense_type : Prop :=
  ∀ {c : ℂ}, c ≠ 0 → closure {z | ∃ p : ℕ, Exp.Repelling c p z} = Julia.J c

/-- Every open disk meeting the Julia set contains a periodic point. -/
def periodic_point_in_julia_disk_type : Prop :=
  ∀ {c : ℂ}, c ≠ 0 → ∀ (w : ℂ) (r : ℝ), (Base.disk w r ∩ Julia.J c).Nonempty →
    ∃ z ∈ Base.disk w r, ∃ p : ℕ, Exp.PeriodicPoint c p z

/-- A plane Julia set admits an increasing sequence of finite unions of
repelling cycles, with at least two points at each stage and dense union. -/
def dense_finite_repelling_cycles_type : Prop :=
  ∀ {c : ℂ}, c ≠ 0 → Julia.J c = univ →
    ∃ Z : ℕ → Finset ℂ, Monotone Z ∧
      (∀ n, 2 ≤ (Z n).card ∧
        ∃ C : Finset (ℕ × ℂ), (∀ q ∈ C, Exp.Repelling c q.1 q.2) ∧
          (↑(Z n) : Set ℂ) = ⋃ q ∈ C, Exp.cycle c q.1 q.2) ∧
      Dense (⋃ n, (↑(Z n) : Set ℂ))

end Specs.YeChenExp.PeriodicDensity
