import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CSpacing
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CShiftCompare

noncomputable section

open Filter
open scoped ENNReal

namespace Specs.YeChenExp.CManyShifts

open CShiftData CShiftCompare CSpacing

/-- Uniform repeated-shift estimates on the middle third. The return time,
coverings, charts, and block and end estimates are the data supplied by the
preceding stages of the comparison. The first index is independent of the shift. -/
def many_shifts_type : Prop :=
  ∀ ε δ D E₀ η M : ℝ, 0 < ε → 0 < δ → 0 < D → 1 ≤ E₀ → 0 < η → 1 ≤ M →
    ∃ j₀ C₀ C a : ℝ, 0 < j₀ ∧ Real.exp 1 ≤ C₀ ∧ 0 < C ∧ 0 < a ∧
      ∀ (l : Filter ℕ) (p : ShiftParameters) (c : ℂ) (Γ : Set ℂ)
        (S : ℕ → ShiftInterval),
        IsShiftComparison l p c Γ S → p.E₀ = E₀ → p.η = η → p.M = M →
        p.j₀ ≤ j₀ → p.C₀ = C₀ →
        ∀ ρ : ℝ, 0 < ρ → ∀ᶠ n in l,
          let s := S n
          let E := shiftEnergy c Γ s
          let σ := shiftSigma c Γ s
          let θ := shiftTheta p c Γ s
          let K := shiftMax p c Γ s
          ∀ (g : ShiftProgression) (χ : ShiftCharts),
            let b := shiftBlock g
            let j₁ := shiftMiddleFirst c Γ s g
            let j₂ := shiftMiddleLast c Γ s g
            let I := shiftMiddle c Γ s g
            let F := shiftPrefixEnergy c Γ s g
            let β := shiftHeight c Γ s g
            greenReturnTime c Γ (s.m + s.lo) ε = (g.T : ℕ∞) →
            IsShiftProgression c Γ s g → HasShiftCovers c Γ s g →
            IsShiftChartFamily c Γ s g χ →
            I.Nonempty →
            (∀ i ∈ I, i + (K + 2) * b ≤ g.N) →
            (∀ i, i + b ≤ g.N → F (i + b) - F i ≤ D * σ ^ (1 / 2 : ℝ)) →
            (∀ k ≤ K, ∀ i, i + k * b ≤ g.N →
              F (i + k * b + 1) - F i ≤ D * (k + 1 : ℕ) * σ ^ (1 / 2 : ℝ)) →
            (∀ i, j₁ - b ≤ i → i ≤ j₂ + b →
              δ * E ≤ F i ∧ δ * E ≤ F (g.N + 1) - F i) →
            ∀ k : ℕ, 1 ≤ k → k ≤ K →
              let Q := shiftOffset g k
              let Iₖ := I.filter fun j => j + Q ∈ I
              |(∑ j ∈ Iₖ, β j ^ 2) - E / 3| ≤ ρ * E ∧
              (∑ j ∈ Iₖ, |β j ^ 2 - β (j + Q) ^ 2|) ≤
                C * (K : ℝ) * Real.sqrt E * σ ^ (1 / 8 : ℝ) ∧
              (∑ j ∈ Iₖ, |β j ^ 2 - β (j + Q) ^ 2|) ≤ ρ * E ∧
              a * E ≤ ∑ j ∈ Iₖ, β j * β (j + Q) ∧
              a * E ≤ ∑ j ∈ Finset.range j₁, β (j + Q) ^ 2 ∧
              (∀ i ≤ j₁, i + Q ≤ g.N ∧
                ENNReal.ofReal (a * E) ≤ shiftGreen c Γ s g i Q ∧
                (shiftGreenAtZero c Γ s g i Q).toReal ≤ C * β i / θ ∧
                (shiftGreenAtZero c Γ s g i Q).toReal ≤ 1) ∧
              a * θ ≤ shiftRadiusRatio c Γ s g j₁ Q

/-- Simultaneous estimates at every shift of each interval in the family.
The radius-drop threshold precedes the energy and multiplicity parameters. -/
def many_shifts_family_type : Prop :=
  ∀ ε δ D : ℝ, 0 < ε → 0 < δ → 0 < D →
    ∃ j₀ : ℝ, 0 < j₀ ∧ ∀ E₀ η M : ℝ, 1 ≤ E₀ → 0 < η → 1 ≤ M →
      ∃ C₀ C a : ℝ, Real.exp 1 ≤ C₀ ∧ 0 < C ∧ 0 < a ∧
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
            let K := shiftMax p c Γ s
            ∀ (g : ShiftProgression) (χ : ShiftCharts),
              let b := shiftBlock g
              let j₁ := shiftMiddleFirst c Γ s g
              let j₂ := shiftMiddleLast c Γ s g
              let I := shiftMiddle c Γ s g
              let F := shiftPrefixEnergy c Γ s g
              let β := shiftHeight c Γ s g
              greenReturnTime c Γ (s.m + s.lo) ε = (g.T : ℕ∞) →
              IsShiftProgression c Γ s g → HasShiftCovers c Γ s g →
              IsShiftChartFamily c Γ s g χ →
              I.Nonempty →
              (∀ i ∈ I, i + (K + 2) * b ≤ g.N) →
              (∀ i, i + b ≤ g.N → F (i + b) - F i ≤ D * σ ^ (1 / 2 : ℝ)) →
              (∀ k ≤ K, ∀ i, i + k * b ≤ g.N →
                F (i + k * b + 1) - F i ≤ D * (k + 1 : ℕ) * σ ^ (1 / 2 : ℝ)) →
              (∀ i, j₁ - b ≤ i → i ≤ j₂ + b →
                δ * E ≤ F i ∧ δ * E ≤ F (g.N + 1) - F i) →
              ∀ k : ℕ, 1 ≤ k → k ≤ K →
                let Q := shiftOffset g k
                let Iₖ := I.filter fun j => j + Q ∈ I
                |(∑ j ∈ Iₖ, β j ^ 2) - E / 3| ≤ ρ * E ∧
                (∑ j ∈ Iₖ, |β j ^ 2 - β (j + Q) ^ 2|) ≤
                  C * (K : ℝ) * Real.sqrt E * σ ^ (1 / 8 : ℝ) ∧
                (∑ j ∈ Iₖ, |β j ^ 2 - β (j + Q) ^ 2|) ≤ ρ * E ∧
                a * E ≤ ∑ j ∈ Iₖ, β j * β (j + Q) ∧
                a * E ≤ ∑ j ∈ Finset.range j₁, β (j + Q) ^ 2 ∧
                (∀ i ≤ j₁, i + Q ≤ g.N ∧
                  ENNReal.ofReal (a * E) ≤ shiftGreen c Γ s g i Q ∧
                  (shiftGreenAtZero c Γ s g i Q).toReal ≤ C * β i / θ ∧
                  (shiftGreenAtZero c Γ s g i Q).toReal ≤ 1) ∧
                a * θ ≤ shiftRadiusRatio c Γ s g j₁ Q

end Specs.YeChenExp.CManyShifts
