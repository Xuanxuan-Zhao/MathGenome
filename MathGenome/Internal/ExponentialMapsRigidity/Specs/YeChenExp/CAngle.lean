import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.COneShift
import Mathlib.Analysis.Calculus.DSlope

noncomputable section

open Filter
open scoped ENNReal

namespace Specs.YeChenExp.CAngle

open CShiftData CShiftCompare CSpacing

def shiftBlockMap (c : ℂ) (g : ShiftProgression) (χ : ShiftCharts) (i : ℕ) (z : ℂ) : ℂ :=
  χ.inverse i ((Exp.f c)^[g.T] (χ.forward (i + shiftBlock g) z))

/-- Since the block map fixes zero, its divided slope is (B_i(z)/z) away
from zero and (B_i'(0)) at zero. -/
def shiftBlockQuotient (c : ℂ) (g : ShiftProgression) (χ : ShiftCharts) (i : ℕ) : ℂ → ℂ :=
  dslope (shiftBlockMap c g χ i) 0

/-- The estimates in C.4 at the shifted mark and the coordinate of the pole. -/
def shift_angle_type : Prop :=
  ∀ ε κ D E₀ : ℝ, 0 < ε → 0 < κ → 0 < D → 1 ≤ E₀ →
    ∃ j₀ C : ℝ, 0 < j₀ ∧ 0 < C ∧
    ∀ (l : Filter ℕ) (p : ShiftParameters) (c : ℂ) (Γ : Set ℂ)
      (S : ℕ → ShiftInterval),
      IsShiftComparison l p c Γ S → p.E₀ = E₀ → p.j₀ ≤ j₀ →
      ∀ᶠ n in l,
        let s := S n
        let E := shiftEnergy c Γ s
        let σ := shiftSigma c Γ s
        let τ := shiftTau c Γ s
        ∀ (g : ShiftProgression) (χ : ShiftCharts),
          let b := shiftBlock g
          let j₁ := shiftMiddleFirst c Γ s g
          let j₂ := shiftMiddleLast c Γ s g
          let P := shiftPrefixEnergy c Γ s g
          let β := shiftHeight c Γ s g
          let w := shiftDiskPoint c s g χ
          let ζ := shiftDirection c Γ s g χ
          greenReturnTime c Γ (s.m + s.lo) ε = (g.T : ℕ∞) →
          IsShiftProgression c Γ s g → HasShiftCovers c Γ s g →
          IsShiftChartFamily c Γ s g χ →
          (shiftMiddle c Γ s g).Nonempty →
          j₂ + 2 * b ≤ g.N →
          (∀ i, i + b ≤ g.N → P (i + b) - P i ≤ D * σ ^ (1 / 2 : ℝ)) →
          (∀ i, j₁ - b ≤ i → i ≤ j₂ + b →
            κ * E ≤ P i ∧ κ * E ≤ P (g.N + 1) - P i) →
          ∀ i ∈ shiftMiddle c Γ s g,
            let F := shiftBlockQuotient c g χ i
            ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ F 0 = (a : ℂ) ∧
              -Real.log a ≤ C * τ ^ 2 ∧
              (∀ z ∈ Base.unitDisk,
                ‖1 - F z‖ ^ 2 ≤ C * τ ^ 2 * (1 - ‖F z‖ ^ 2) / (1 - ‖z‖)) ∧
              ‖w i - w (i + b)‖ ≤ C * τ ∧
              β (i + b) * ‖ζ i - ζ (i + b)‖ ≤ C * τ * β i

/-- Angle estimates (4.19)–(4.20) for varying maps and boundaries. -/
def shift_angle_family_type : Prop :=
  ∀ ε κ D : ℝ, 0 < ε → 0 < κ → 0 < D →
    ∃ j₀ : ℝ, 0 < j₀ ∧ ∀ E₀ : ℝ, 1 ≤ E₀ →
      ∃ C : ℝ, 0 < C ∧
        ∀ (l : Filter ℕ) (p : ShiftParameters) (cs : ℕ → ℂ) (Γs : ℕ → Set ℂ)
          (S : ℕ → ShiftInterval),
          IsShiftComparisonFamily l p cs Γs S → p.E₀ = E₀ → p.j₀ ≤ j₀ →
          ∀ᶠ n in l,
            let c := cs n
            let Γ := Γs n
            let s := S n
            let E := shiftEnergy c Γ s
            let σ := shiftSigma c Γ s
            let τ := shiftTau c Γ s
            ∀ (g : ShiftProgression) (χ : ShiftCharts),
              let b := shiftBlock g
              let j₁ := shiftMiddleFirst c Γ s g
              let j₂ := shiftMiddleLast c Γ s g
              let P := shiftPrefixEnergy c Γ s g
              let β := shiftHeight c Γ s g
              let w := shiftDiskPoint c s g χ
              let ζ := shiftDirection c Γ s g χ
              greenReturnTime c Γ (s.m + s.lo) ε = (g.T : ℕ∞) →
              IsShiftProgression c Γ s g → HasShiftCovers c Γ s g →
              IsShiftChartFamily c Γ s g χ →
              (shiftMiddle c Γ s g).Nonempty →
              j₂ + 2 * b ≤ g.N →
              (∀ i, i + b ≤ g.N → P (i + b) - P i ≤ D * σ ^ (1 / 2 : ℝ)) →
              (∀ i, j₁ - b ≤ i → i ≤ j₂ + b →
                κ * E ≤ P i ∧ κ * E ≤ P (g.N + 1) - P i) →
              ∀ i ∈ shiftMiddle c Γ s g,
                let F := shiftBlockQuotient c g χ i
                ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ F 0 = (a : ℂ) ∧
                  -Real.log a ≤ C * τ ^ 2 ∧
                  (∀ z ∈ Base.unitDisk,
                    ‖1 - F z‖ ^ 2 ≤ C * τ ^ 2 * (1 - ‖F z‖ ^ 2) / (1 - ‖z‖)) ∧
                  ‖w i - w (i + b)‖ ≤ C * τ ∧
                  β (i + b) * ‖ζ i - ζ (i + b)‖ ≤ C * τ * β i

end Specs.YeChenExp.CAngle
