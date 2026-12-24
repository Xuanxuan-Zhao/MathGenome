import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CMomentDef
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.COneShift

noncomputable section

open Filter MeasureTheory

namespace Specs.YeChenExp.CMoments

open CShiftData CShiftCompare CSpacing CChainDef CMomentDef

/-- The first moment and the sum of the diagonal terms in (4.14)–(4.15).
The interpolation and the driving kernel range over all choices satisfying
the variation hypotheses on the central chain. Index windows are half open,
with endpoints allowed to coincide. -/
def comparison_moments_type : Prop :=
  ∀ ε κ D E₀ : ℝ, 0 < ε → 0 < κ → 0 < D → 1 ≤ E₀ →
    ∃ j₀ C : ℝ, 0 < j₀ ∧ 0 < C ∧
    ∀ (l : Filter ℕ) (p : ShiftParameters) (c : ℂ) (Γ : Set ℂ)
      (S : ℕ → ShiftInterval),
      IsShiftComparison l p c Γ S → p.E₀ = E₀ → p.j₀ ≤ j₀ →
      ∀ᶠ n in l,
        let s := S n
        let E := shiftEnergy c Γ s
        let σ := shiftSigma c Γ s
        let θ := shiftTheta p c Γ s
        let L := shiftLog p c Γ s
        ∀ (g : ShiftProgression) (χ : ShiftCharts),
          let b := shiftBlock g
          let j₁ := shiftMiddleFirst c Γ s g
          let j₂ := shiftMiddleLast c Γ s g
          let P := shiftPrefixEnergy c Γ s g
          let β := shiftHeight c Γ s g
          let I := shiftMiddle c Γ s g
          let v := fun i => (shiftGreenAtZero c Γ s g i b).toReal
          let Λ := fun i => shiftLogRadiusRatio c Γ s g i b
          greenReturnTime c Γ (s.m + s.lo) ε = (g.T : ℕ∞) →
          IsShiftProgression c Γ s g → HasShiftCovers c Γ s g →
          IsShiftChartFamily c Γ s g χ →
          I.Nonempty →
          j₂ + 2 * b ≤ g.N →
          (∀ i, i + b ≤ g.N → P (i + b) - P i ≤ D * σ ^ (1 / 2 : ℝ)) →
          (∀ i, j₁ - b ≤ i → i ≤ j₂ + b →
            κ * E ≤ P i ∧ κ * E ≤ P (g.N + 1) - P i) →
          ∀ (U : ℝ → Set ℂ) (ν : ChainDrivingKernel),
            let Ω := momentChain c Γ s
            let J := chainEndTime Ω
            let ω := chainDrivingMeasure J ν
            let A := fun i (q : ℝ × Base.T) => momentTerm c Γ s g U i q.1 q.2
            let Sₘ := fun q : ℝ × Base.T => momentSum c Γ s g U q.1 q.2
            IsChainInterpolation Ω U → HasChainVariation U J ν →
            (∀ i ∈ I, Measurable (A i) ∧ (∀ q, 0 ≤ A i q) ∧
              Integrable (A i) ω ∧ Integrable (fun q => A i q ^ 2) ω) ∧
            Measurable Sₘ ∧ Integrable Sₘ ω ∧
            2 * (∫ q, Sₘ q ∂ω) = ∑ i ∈ I, (v i ^ 2 - β (i + b) ^ 2) ∧
            (∑ i ∈ I, ∫ q, A i q ^ 2 ∂ω) ≤ ∑ i ∈ I, v i ^ 2 * Λ i ∧
            (∑ i ∈ I, v i ^ 2 * Λ i) ≤ C * θ⁻¹ * L

/-- The first and diagonal moments for each allowed interpolation of each
interval in the family. -/
def comparison_moments_family_type : Prop :=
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
            let θ := shiftTheta p c Γ s
            let L := shiftLog p c Γ s
            ∀ (g : ShiftProgression) (χ : ShiftCharts),
              let b := shiftBlock g
              let j₁ := shiftMiddleFirst c Γ s g
              let j₂ := shiftMiddleLast c Γ s g
              let P := shiftPrefixEnergy c Γ s g
              let β := shiftHeight c Γ s g
              let I := shiftMiddle c Γ s g
              let v := fun i => (shiftGreenAtZero c Γ s g i b).toReal
              let Λ := fun i => shiftLogRadiusRatio c Γ s g i b
              greenReturnTime c Γ (s.m + s.lo) ε = (g.T : ℕ∞) →
              IsShiftProgression c Γ s g → HasShiftCovers c Γ s g →
              IsShiftChartFamily c Γ s g χ →
              I.Nonempty →
              j₂ + 2 * b ≤ g.N →
              (∀ i, i + b ≤ g.N → P (i + b) - P i ≤ D * σ ^ (1 / 2 : ℝ)) →
              (∀ i, j₁ - b ≤ i → i ≤ j₂ + b →
                κ * E ≤ P i ∧ κ * E ≤ P (g.N + 1) - P i) →
              ∀ (U : ℝ → Set ℂ) (ν : ChainDrivingKernel),
                let Ω := momentChain c Γ s
                let J := chainEndTime Ω
                let ω := chainDrivingMeasure J ν
                let A := fun i (q : ℝ × Base.T) => momentTerm c Γ s g U i q.1 q.2
                let Sₘ := fun q : ℝ × Base.T => momentSum c Γ s g U q.1 q.2
                IsChainInterpolation Ω U → HasChainVariation U J ν →
                (∀ i ∈ I, Measurable (A i) ∧ (∀ q, 0 ≤ A i q) ∧
                  Integrable (A i) ω ∧ Integrable (fun q => A i q ^ 2) ω) ∧
                Measurable Sₘ ∧ Integrable Sₘ ω ∧
                2 * (∫ q, Sₘ q ∂ω) = ∑ i ∈ I, (v i ^ 2 - β (i + b) ^ 2) ∧
                (∑ i ∈ I, ∫ q, A i q ^ 2 ∂ω) ≤ ∑ i ∈ I, v i ^ 2 * Λ i ∧
                (∑ i ∈ I, v i ^ 2 * Λ i) ≤ C * θ⁻¹ * L

end Specs.YeChenExp.CMoments
