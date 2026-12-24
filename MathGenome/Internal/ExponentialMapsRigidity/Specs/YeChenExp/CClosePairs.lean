import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CMoments

noncomputable section

open Filter MeasureTheory
open scoped ENNReal

namespace Specs.YeChenExp.CClosePairs

open CShiftData CShiftCompare CSpacing CChainDef CMomentDef

/-- The close partners of a middle index, counted by index even at a common mark. -/
def closePartners (c : ℂ) (Γ : Set ℂ) (s : ShiftInterval) (g : ShiftProgression)
    (L : ℝ) (i : ℕ) : Finset ℕ := by
  classical
  exact (shiftMiddle c Γ s g).filter fun j =>
    i ≠ j ∧ max i j - min i j < shiftBlock g ∧
      ENNReal.ofReal L < momentLagGreen c Γ s g (max i j) (max i j - min i j)

/-- The geometric count and the diagonal-plus-close part of the second moment
in Appendix C.4. The cutoff is an extended-real comparison, so a Green pole
counts as close. The constants are uniform in the number-of-shifts parameter. -/
def comparison_close_pairs_type : Prop :=
  ∀ ε κ D E₀ η M : ℝ, 0 < ε → 0 < κ → 0 < D → 1 ≤ E₀ → 0 < η → 1 ≤ M →
    ∃ j₀ C₀min a C : ℝ, 0 < j₀ ∧ 0 < C₀min ∧ 0 < a ∧ 0 < C ∧
    ∀ (l : Filter ℕ) (p : ShiftParameters) (c : ℂ) (Γ : Set ℂ)
      (S : ℕ → ShiftInterval),
      IsShiftComparison l p c Γ S → p.E₀ = E₀ → p.η = η → p.M = M →
      p.j₀ ≤ j₀ → C₀min ≤ p.C₀ →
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
          let I := shiftMiddle c Γ s g
          let z := shiftPoint c s g
          let ρ := fun i => CHeightDef.lagRadius c Γ s.x s.q s.m (shiftLag g (i + b))
          let partners := closePartners c Γ s g L
          greenReturnTime c Γ (s.m + s.lo) ε = (g.T : ℕ∞) →
          IsShiftProgression c Γ s g → HasShiftCovers c Γ s g →
          IsShiftChartFamily c Γ s g χ →
          I.Nonempty →
          j₂ + 2 * b ≤ g.N →
          (∀ i, i + b ≤ g.N → P (i + b) - P i ≤ D * σ ^ (1 / 2 : ℝ)) →
          (∀ i, j₁ - b ≤ i → i ≤ j₂ + b →
            κ * E ≤ P i ∧ κ * E ≤ P (g.N + 1) - P i) →
          (∀ i ∈ I, ((partners i).card : ℝ) ≤ C * L ∧
            (∀ j ∈ partners i,
              let V := shiftPiece c Γ s g (max i j)
              let Rᵢ := Geometry.conformalRadius (shiftPiece c Γ s g i) (z i)
              let R := Geometry.conformalRadius V (z i)
              z i ∈ V ∧ z j ∈ V ∧
              a * θ * Rᵢ ≤ R ∧ R ≤ Rᵢ ∧
              a * θ * R ≤ ρ j ∧ ρ j ≤ C * R ∧
              a * θ ^ 2 * Rᵢ ≤ ρ j ∧ ρ j ≤ C * Rᵢ ∧
              ‖z i - z j‖ ≤ C * θ * R / p.C₀ ∧ ‖z i - z j‖ ≤ 5 * ρ j) ∧
            (∀ j ∈ insert i (partners i), ∀ k ∈ insert i (partners i),
              shiftLag g (j + b) ≤ shiftLag g (k + b) + 2 * g.T)) ∧
          ∀ (U : ℝ → Set ℂ) (ν : ChainDrivingKernel),
            let Ω := momentChain c Γ s
            let J := chainEndTime Ω
            let ω := chainDrivingMeasure J ν
            let A := fun i (q : ℝ × Base.T) => momentTerm c Γ s g U i q.1 q.2
            IsChainInterpolation Ω U → HasChainVariation U J ν →
            (∀ i ∈ I, ∀ j ∈ I, i < j → b ≤ j - i → ∀ q, A i q * A j q = 0) ∧
            (∑ i ∈ I, ∫ q, A i q ^ 2 ∂ω) +
              2 * (∑ i ∈ I, ∑ j ∈ (partners i).filter (fun j => i < j),
                ∫ q, A i q * A j q ∂ω) ≤ C * θ⁻¹ * L ^ 2

/-- The close-pair count and integral estimate with one cutoff threshold for
the entire family. -/
def comparison_close_pairs_family_type : Prop :=
  ∀ ε κ D : ℝ, 0 < ε → 0 < κ → 0 < D →
    ∃ j₀ : ℝ, 0 < j₀ ∧ ∀ E₀ η M : ℝ, 1 ≤ E₀ → 0 < η → 1 ≤ M →
      ∃ C₀min a C : ℝ, 0 < C₀min ∧ 0 < a ∧ 0 < C ∧
        ∀ (l : Filter ℕ) (p : ShiftParameters) (cs : ℕ → ℂ) (Γs : ℕ → Set ℂ)
          (S : ℕ → ShiftInterval),
          IsShiftComparisonFamily l p cs Γs S → p.E₀ = E₀ → p.η = η → p.M = M →
          p.j₀ ≤ j₀ → C₀min ≤ p.C₀ →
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
              let I := shiftMiddle c Γ s g
              let z := shiftPoint c s g
              let ρ := fun i => CHeightDef.lagRadius c Γ s.x s.q s.m (shiftLag g (i + b))
              let partners := closePartners c Γ s g L
              greenReturnTime c Γ (s.m + s.lo) ε = (g.T : ℕ∞) →
              IsShiftProgression c Γ s g → HasShiftCovers c Γ s g →
              IsShiftChartFamily c Γ s g χ →
              I.Nonempty →
              j₂ + 2 * b ≤ g.N →
              (∀ i, i + b ≤ g.N → P (i + b) - P i ≤ D * σ ^ (1 / 2 : ℝ)) →
              (∀ i, j₁ - b ≤ i → i ≤ j₂ + b →
                κ * E ≤ P i ∧ κ * E ≤ P (g.N + 1) - P i) →
              (∀ i ∈ I, ((partners i).card : ℝ) ≤ C * L ∧
                (∀ j ∈ partners i,
                  let V := shiftPiece c Γ s g (max i j)
                  let Rᵢ := Geometry.conformalRadius (shiftPiece c Γ s g i) (z i)
                  let R := Geometry.conformalRadius V (z i)
                  z i ∈ V ∧ z j ∈ V ∧
                  a * θ * Rᵢ ≤ R ∧ R ≤ Rᵢ ∧
                  a * θ * R ≤ ρ j ∧ ρ j ≤ C * R ∧
                  a * θ ^ 2 * Rᵢ ≤ ρ j ∧ ρ j ≤ C * Rᵢ ∧
                  ‖z i - z j‖ ≤ C * θ * R / p.C₀ ∧ ‖z i - z j‖ ≤ 5 * ρ j) ∧
                (∀ j ∈ insert i (partners i), ∀ k ∈ insert i (partners i),
                  shiftLag g (j + b) ≤ shiftLag g (k + b) + 2 * g.T)) ∧
              ∀ (U : ℝ → Set ℂ) (ν : ChainDrivingKernel),
                let Ω := momentChain c Γ s
                let J := chainEndTime Ω
                let ω := chainDrivingMeasure J ν
                let A := fun i (q : ℝ × Base.T) => momentTerm c Γ s g U i q.1 q.2
                IsChainInterpolation Ω U → HasChainVariation U J ν →
                (∀ i ∈ I, ∀ j ∈ I, i < j → b ≤ j - i → ∀ q, A i q * A j q = 0) ∧
                (∑ i ∈ I, ∫ q, A i q ^ 2 ∂ω) +
                  2 * (∑ i ∈ I, ∑ j ∈ (partners i).filter (fun j => i < j),
                    ∫ q, A i q * A j q ∂ω) ≤ C * θ⁻¹ * L ^ 2

end Specs.YeChenExp.CClosePairs
