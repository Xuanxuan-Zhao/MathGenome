import MathGenome.Internal.SingleVariableAnalysis.SingleVariableAnalysis.Ch10.OneEndpoint
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals

/-! R057-D03-215. Proper integrals for arbitrary real cell values. -/
open SingleVariableAnalysis.Riemann SingleVariableAnalysis.Riemann.Improper
namespace Specs.NotesR057.D03.U215

abbrev stepType := (ℕ → ℝ) → ℝ → ℝ
noncomputable def stepValue : stepType := fun u x => if 1 ≤ x then u ⌊x⌋₊ else 0

def step_on_cell : Prop :=
  ∀ (u : ℕ → ℝ) {n : ℕ}, 1 ≤ n → ∀ {x : ℝ}, (n : ℝ) ≤ x → x < n + 1 →
    stepValue u x = u n

def step_integral : Prop :=
  ∀ (u : ℕ → ℝ) {t : ℝ}, 1 ≤ t → ∃ h : RealIntegrable (stepValue u) 1 t,
    realIntegral (stepValue u) h =
      (∑ n ∈ Finset.Ico 1 ⌊t⌋₊, u n) + (t - ⌊t⌋₊) * u ⌊t⌋₊

def step_error : Prop :=
  ∀ (u : ℕ → ℝ) {t : ℝ}, 1 ≤ t → ∀ h : RealIntegrable (stepValue u) 1 t,
    |realIntegral (stepValue u) h - ∑ n ∈ Finset.Ico 1 ⌊t⌋₊, u n| ≤ |u ⌊t⌋₊|

def step_regular : Prop :=
  ∀ u : ℕ → ℝ, RightRegular .real (stepValue u) 1 ⊤

def step_truncation : Prop :=
  ∀ (u : ℕ → ℝ) (h : RightRegular .real (stepValue u) 1 ⊤) (t : RightIndex 1 ⊤),
    (show ℝ from RightTruncation .real (stepValue u) 1 ⊤ h t) =
      (∑ n ∈ Finset.Ico 1 ⌊t.val⌋₊, u n) + (t.val - ⌊t.val⌋₊) * u ⌊t.val⌋₊

end Specs.NotesR057.D03.U215
