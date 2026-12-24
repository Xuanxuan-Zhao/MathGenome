import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CAngle
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CInclusionLoss

noncomputable section

open Filter
open scoped ENNReal

namespace Specs.YeChenExp.CMassShift

open CShiftData CShiftCompare CSpacing

/-- The squared-height comparison for a single block shift, uniformly on
the middle third. The arbitrary error tolerance expresses the uniform
little-o estimate in (4.21), including for varying progressions and charts. -/
def mass_shift_type : Prop :=
  ∀ ε δ D E₀ η M : ℝ, 0 < ε → 0 < δ → 0 < D → 1 ≤ E₀ → 0 < η → 1 ≤ M →
    ∃ j₀ C₀ C : ℝ, 0 < j₀ ∧ Real.exp 1 ≤ C₀ ∧ 0 < C ∧
      ∀ (l : Filter ℕ) (p : ShiftParameters) (c : ℂ) (Γ : Set ℂ)
        (S : ℕ → ShiftInterval),
        IsShiftComparison l p c Γ S → p.E₀ = E₀ → p.η = η → p.M = M →
        p.j₀ ≤ j₀ → p.C₀ = C₀ →
        ∀ ρ : ℝ, 0 < ρ → ∀ᶠ n in l,
          let s := S n
          let E := shiftEnergy c Γ s
          let σ := shiftSigma c Γ s
          let θ := shiftTheta p c Γ s
          let τ := shiftTau c Γ s
          ∀ (g : ShiftProgression) (χ : ShiftCharts),
            let b := shiftBlock g
            let j₁ := shiftMiddleFirst c Γ s g
            let j₂ := shiftMiddleLast c Γ s g
            let I := shiftMiddle c Γ s g
            let F := shiftPrefixEnergy c Γ s g
            let m := fun i => shiftHeight c Γ s g i ^ 2
            let P := shiftPoissonKernel c Γ s g χ
            let Z := fun i => (P i - 1) / (P i + 1)
            greenReturnTime c Γ (s.m + s.lo) ε = (g.T : ℕ∞) →
            IsShiftProgression c Γ s g → HasShiftCovers c Γ s g →
            IsShiftChartFamily c Γ s g χ →
            I.Nonempty → j₂ + 2 * b ≤ g.N →
            (∀ i, i + b ≤ g.N → F (i + b) - F i ≤ D * σ ^ (1 / 2 : ℝ)) →
            (∀ i, j₁ - b ≤ i → i ≤ j₂ + b →
              δ * E ≤ F i ∧ δ * E ≤ F (g.N + 1) - F i) →
            (∑ i ∈ I, |m i * P i ^ 2 - m (i + b)|) ≤ C * θ⁻¹ ^ 3 * τ ^ 2 ∧
            (∑ i ∈ I, |m i * P i ^ 2 - m (i + b)|) ≤ ρ * τ ∧
            (∑ i ∈ I, m (i + b) * |Z i - Z (i + b)|) ≤ C * τ ∧
            (∑ i ∈ I, m i * (P i - 1) ^ 2) ≤ C * τ ∧
            (∑ i ∈ I, m i * (P i + 1) ^ 2) ≤ C * E ∧
            (∑ i ∈ I, |m i - m (i + b)|) ≤ C * Real.sqrt E * σ ^ (1 / 8 : ℝ)

/-- The mass comparison (4.21)–(4.22) for a varying family. -/
def mass_shift_family_type : Prop :=
  ∀ ε δ D : ℝ, 0 < ε → 0 < δ → 0 < D →
    ∃ j₀ : ℝ, 0 < j₀ ∧ ∀ E₀ η M : ℝ, 1 ≤ E₀ → 0 < η → 1 ≤ M →
      ∃ C₀ C : ℝ, Real.exp 1 ≤ C₀ ∧ 0 < C ∧
        ∀ (l : Filter ℕ) (p : ShiftParameters) (cs : ℕ → ℂ) (Γs : ℕ → Set ℂ)
          (S : ℕ → ShiftInterval),
          IsShiftComparisonFamily l p cs Γs S → p.E₀ = E₀ → p.η = η → p.M = M →
          p.j₀ ≤ j₀ → p.C₀ = C₀ →
          ∀ ρ : ℝ, 0 < ρ → ∀ᶠ n in l,
            let c := cs n
            let Γ := Γs n
            let s := S n
            let E := shiftEnergy c Γ s
            let σ := shiftSigma c Γ s
            let θ := shiftTheta p c Γ s
            let τ := shiftTau c Γ s
            ∀ (g : ShiftProgression) (χ : ShiftCharts),
              let b := shiftBlock g
              let j₁ := shiftMiddleFirst c Γ s g
              let j₂ := shiftMiddleLast c Γ s g
              let I := shiftMiddle c Γ s g
              let F := shiftPrefixEnergy c Γ s g
              let m := fun i => shiftHeight c Γ s g i ^ 2
              let P := shiftPoissonKernel c Γ s g χ
              let Z := fun i => (P i - 1) / (P i + 1)
              greenReturnTime c Γ (s.m + s.lo) ε = (g.T : ℕ∞) →
              IsShiftProgression c Γ s g → HasShiftCovers c Γ s g →
              IsShiftChartFamily c Γ s g χ →
              I.Nonempty → j₂ + 2 * b ≤ g.N →
              (∀ i, i + b ≤ g.N → F (i + b) - F i ≤ D * σ ^ (1 / 2 : ℝ)) →
              (∀ i, j₁ - b ≤ i → i ≤ j₂ + b →
                δ * E ≤ F i ∧ δ * E ≤ F (g.N + 1) - F i) →
              (∑ i ∈ I, |m i * P i ^ 2 - m (i + b)|) ≤ C * θ⁻¹ ^ 3 * τ ^ 2 ∧
              (∑ i ∈ I, |m i * P i ^ 2 - m (i + b)|) ≤ ρ * τ ∧
              (∑ i ∈ I, m (i + b) * |Z i - Z (i + b)|) ≤ C * τ ∧
              (∑ i ∈ I, m i * (P i - 1) ^ 2) ≤ C * τ ∧
              (∑ i ∈ I, m i * (P i + 1) ^ 2) ≤ C * E ∧
              (∑ i ∈ I, |m i - m (i + b)|) ≤ C * Real.sqrt E * σ ^ (1 / 8 : ℝ)

end Specs.YeChenExp.CMassShift
