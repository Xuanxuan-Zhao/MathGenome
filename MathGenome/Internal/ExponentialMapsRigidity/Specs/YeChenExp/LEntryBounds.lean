import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LEntries

open Function Set

namespace Specs.YeChenExp.LEntryBounds

open Exp LEntries Scales

/-- At each scale the first positive hit exists and is the least positive hit. -/
def firstEntryTime_spec : Prop :=
  ∀ {c : ℂ} {Γ E : Set ℂ} {μ : ℂ → ℂ} {U : Limits.FreeUltrafilter}
    {r : ℕ → ℝ} {α : ℝ}, FirstEntrySource c Γ μ E →
    IsScale U r → IsEntryRadius c U r α →
    ∀ n x, x ∈ E →
      let Q := orbitFirstEntryTime c r α n x
      1 ≤ Q ∧ ‖(f c)^[Q] x‖ ≤ α * r n ∧
        ∀ j : ℕ, 1 ≤ j → j < Q → α * r n < ‖(f c)^[j] x‖

/-- Both entry functions are Borel, even with their total representatives on the plane. -/
def measurableFirstEntry_spec : Prop :=
  ∀ (c : ℂ) (r : ℕ → ℝ) (α : ℝ) (n : ℕ),
    Measurable (orbitFirstEntryTime c r α n) ∧ Measurable (rescaledFirstEntry c r α n)

/-- Each prescribed finite time is exceeded uniformly at all sufficiently small scales. -/
def firstEntryTimeUniform_spec : Prop :=
  ∀ {c : ℂ} {Γ E : Set ℂ} {μ : ℂ → ℂ} {U : Limits.FreeUltrafilter}
    {r : ℕ → ℝ} {α : ℝ}, c ≠ 0 → FirstEntrySource c Γ μ E →
    IsEntryRadius c U r α →
    ∀ N : ℕ, ∃ δ : ℝ, 0 < δ ∧
      ∀ n, 0 < r n → r n < δ → ∀ x ∈ E, N < orbitFirstEntryTime c r α n x

/-- Uniform strict record and exponential bounds, with arbitrary error in the exponent. -/
def firstEntryRecordBounds_spec : Prop :=
  ∀ {c : ℂ} {Γ E : Set ℂ} {μ : ℂ → ℂ} {U : Limits.FreeUltrafilter}
    {r : ℕ → ℝ} {α : ℝ}, c ≠ 0 → FirstEntrySource c Γ μ E →
    IsEntryRadius c U r α →
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ n, 0 < r n → r n < δ → ∀ x ∈ E,
        (∀ j < orbitFirstEntryTime c r α n x, α * r n < ‖(f c)^[j] x‖) ∧
        α * Real.exp (-ε) ≤ ‖rescaledFirstEntry c r α n x‖ ∧
        ‖rescaledFirstEntry c r α n x‖ ≤ α

end Specs.YeChenExp.LEntryBounds
