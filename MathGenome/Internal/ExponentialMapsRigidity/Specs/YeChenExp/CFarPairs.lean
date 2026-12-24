import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CMomentDef
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.COneShift

noncomputable section

open Filter MeasureTheory
open scoped ENNReal

namespace Specs.YeChenExp.CFarPairs

open CShiftData CShiftCompare CSpacing CChainDef CMomentDef

/-- The estimates of (4.16) and the sum over the distant Green pairs
at each fixed separation. The row sequence retains poles until the
finiteness condition holds, with a zero row just beyond the last index. -/
def comparison_far_pairs_type : Prop :=
  ∀ ε κ D E₀ : ℝ, 0 < ε → 0 < κ → 0 < D → 1 ≤ E₀ →
    ∃ j₀ C : ℝ, 0 < j₀ ∧ 0 < C ∧
    ∀ (l : Filter ℕ) (p : ShiftParameters) (c : ℂ) (Γ : Set ℂ)
      (S : ℕ → ShiftInterval),
      IsShiftComparison l p c Γ S → p.E₀ = E₀ → p.j₀ ≤ j₀ →
      ∀ᶠ n in l,
        let s := S n
        let E := shiftEnergy c Γ s
        let σ := shiftSigma c Γ s
        let L := shiftLog p c Γ s
        ∀ (g : ShiftProgression) (χ : ShiftCharts),
          let b := shiftBlock g
          let j₁ := shiftMiddleFirst c Γ s g
          let j₂ := shiftMiddleLast c Γ s g
          let P := shiftPrefixEnergy c Γ s g
          let I := shiftMiddle c Γ s g
          let v := fun i => (shiftGreenAtZero c Γ s g i b).toReal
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
            let Y := momentLagGreen c Γ s g
            IsChainInterpolation Ω U → HasChainVariation U J ν →
            ∀ k : ℕ, 1 ≤ k → k < b →
              (∀ j ∈ I, j - k ∈ I → Y j k ≤ ENNReal.ofReal L →
                let h := (Geometry.green (shiftPiece c Γ s g j) 0
                  (shiftPoint c s g (j - k))).toReal
                let B := v j * h * (Y j k).toReal
                (∫ q, A (j - k) q * A j q ∂ω) ≤ B ∧
                B ≤ C * ((Y j k).toReal ^ 2 - (Y (j + 1) k).toReal ^ 2)) ∧
              (∀ a d : ℕ, j₁ ≤ a → a ≤ d → d ≤ j₂ + 1 → Y a k < ⊤ →
                Y d k < ⊤ ∧ Y d k ≤ Y a k) ∧
              (∑ j ∈ I.filter (fun j => j - k ∈ I ∧ Y j k ≤ ENNReal.ofReal L),
                ∫ q, A (j - k) q * A j q ∂ω) ≤
                C * (min (Y j₁ k) (ENNReal.ofReal L)).toReal ^ 2

/-- Estimate (4.16) and its telescoping bound for a varying family. -/
def comparison_far_pairs_family_type : Prop :=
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
            let L := shiftLog p c Γ s
            ∀ (g : ShiftProgression) (χ : ShiftCharts),
              let b := shiftBlock g
              let j₁ := shiftMiddleFirst c Γ s g
              let j₂ := shiftMiddleLast c Γ s g
              let P := shiftPrefixEnergy c Γ s g
              let I := shiftMiddle c Γ s g
              let v := fun i => (shiftGreenAtZero c Γ s g i b).toReal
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
                let Y := momentLagGreen c Γ s g
                IsChainInterpolation Ω U → HasChainVariation U J ν →
                ∀ k : ℕ, 1 ≤ k → k < b →
                  (∀ j ∈ I, j - k ∈ I → Y j k ≤ ENNReal.ofReal L →
                    let h := (Geometry.green (shiftPiece c Γ s g j) 0
                      (shiftPoint c s g (j - k))).toReal
                    let B := v j * h * (Y j k).toReal
                    (∫ q, A (j - k) q * A j q ∂ω) ≤ B ∧
                    B ≤ C * ((Y j k).toReal ^ 2 - (Y (j + 1) k).toReal ^ 2)) ∧
                  (∀ a d : ℕ, j₁ ≤ a → a ≤ d → d ≤ j₂ + 1 → Y a k < ⊤ →
                    Y d k < ⊤ ∧ Y d k ≤ Y a k) ∧
                  (∑ j ∈ I.filter (fun j => j - k ∈ I ∧ Y j k ≤ ENNReal.ofReal L),
                    ∫ q, A (j - k) q * A j q ∂ω) ≤
                    C * (min (Y j₁ k) (ENNReal.ofReal L)).toReal ^ 2

end Specs.YeChenExp.CFarPairs
