import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CMomentDef
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CShiftCompare
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CSpacing
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CTruncDef

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

namespace Specs.YeChenExp.CInclusionLoss

open CShiftData CShiftCompare CSpacing CChainDef CMomentDef CTruncDef

/-- Indices of marks available at time `K`. The count retains repeated marks
and uses the same half-open windows as the summands of the moment. -/
def inclusionActive (c : ℂ) (Γ : Set ℂ) (s : ShiftInterval)
    (g : ShiftProgression) (K : ℝ) : Finset ℕ := by
  classical
  exact (shiftMiddle c Γ s g).filter fun i =>
    K ∈ Ico (momentTime c Γ s g i) (momentTime c Γ s g (i + shiftBlock g))

/-- The second moment and the directional first-moment estimate of Appendix C.4,
including the loss of the squares of the heights in (4.18). The cutoff constant
is fixed before the free parameter `A` of the repeated-shift argument. -/
def comparison_inclusion_loss_type : Prop := by
  classical
  exact ∀ ε δ D E₀ η M : ℝ, 0 < ε → 0 < δ → 0 < D → 1 ≤ E₀ → 0 < η → 1 ≤ M →
    ∃ j₀ C₀ a κ C : ℝ, 0 < j₀ ∧ Real.exp 1 ≤ C₀ ∧ 0 < a ∧ 0 < κ ∧ 0 < C ∧
    ∀ (l : Filter ℕ) (p : ShiftParameters) (c : ℂ) (Γ : Set ℂ)
      (S : ℕ → ShiftInterval),
      IsShiftComparison l p c Γ S → p.E₀ = E₀ → p.η = η → p.M = M →
      p.j₀ ≤ j₀ → p.C₀ = C₀ →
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
          let β := shiftHeight c Γ s g
          let v := fun i => (shiftGreenAtZero c Γ s g i b).toReal
          let Ω := momentChain c Γ s
          let J := chainEndTime Ω
          greenReturnTime c Γ (s.m + s.lo) ε = (g.T : ℕ∞) →
          IsShiftProgression c Γ s g → HasShiftCovers c Γ s g →
          IsShiftChartFamily c Γ s g χ →
          I.Nonempty → j₂ + 2 * b ≤ g.N →
          (∀ i, i + b ≤ g.N → P (i + b) - P i ≤ D * σ ^ (1 / 2 : ℝ)) →
          (∀ i, j₁ - b ≤ i → i ≤ j₂ + b →
            δ * E ≤ P i ∧ δ * E ≤ P (g.N + 1) - P i) →
          (∃ (U : ℝ → Set ℂ) (ν : ChainDrivingKernel),
            IsChainInterpolation Ω U ∧ HasChainVariation U J ν) ∧
          (∀ (U : ℝ → Set ℂ) (ν : ChainDrivingKernel),
            let ω := chainDrivingMeasure J ν
            let Sₘ := fun q : ℝ × Base.T => momentSum c Γ s g U q.1 q.2
            let α := fun q : ℝ × Base.T => chainDirectionalLoss U s.rStar q.1 q.2
            IsChainInterpolation Ω U → HasChainVariation U J ν →
            Integrable (fun q => Sₘ q ^ 2) ω ∧
            (∫ q, Sₘ q ^ 2 ∂ω) ≤ C * θ⁻¹ ^ 3 ∧
            (∫ q, α q ∂ω) ≤ min J (C * (chainInitialRadius Ω / s.rStar)) ∧
            min J (C * (chainInitialRadius Ω / s.rStar)) ≤ C * σ ∧
            ω {q | 1 / 2 < α q} ≤ ENNReal.ofReal (C * σ) ∧
            (∀ K ∈ Icc 0 J,
              let H := inclusionActive c Γ s g K
              (∀ i ∈ H, ∀ j ∈ H, i ≤ j →
                shiftLag g (j + b) < shiftLag g (i + b) + g.T) ∧
              (∀ i ∈ H,
                let ρ := CHeightDef.lagRadius c Γ s.x s.q s.m (shiftLag g (i + b))
                shiftPiece c Γ s g (i + b) ⊆ U K ∧ U K ⊆ shiftPiece c Γ s g i ∧
                a * θ * Geometry.conformalRadius (U K) (z i) ≤ ρ ∧
                ρ ≤ Geometry.conformalRadius (U K) (z i)) ∧
              (∀ w : ℂ, (↑(H.filter (fun i =>
                w ∈ Geometry.hyperbolicBall (U K) (z i)
                  (ENNReal.ofReal (κ * θ)))).card : ℝ) ≤ C * L) ∧
              ∀ ξ : Base.T, α (K, ξ) ≤ 1 / 2 →
                Sₘ (K, ξ) ≤ C * θ⁻¹ ^ 2 * L * α (K, ξ))) ∧
          (∑ i ∈ I, (v i ^ 2 - β (i + b) ^ 2)) ≤
            C * θ⁻¹ ^ 3 * Real.sqrt σ

/-- The second moment and the directional inclusion loss in a varying family. -/
def comparison_inclusion_loss_family_type : Prop := by
  classical
  exact ∀ ε δ D : ℝ, 0 < ε → 0 < δ → 0 < D →
    ∃ j₀ : ℝ, 0 < j₀ ∧ ∀ E₀ η M : ℝ, 1 ≤ E₀ → 0 < η → 1 ≤ M →
      ∃ C₀ a κ C : ℝ, Real.exp 1 ≤ C₀ ∧ 0 < a ∧ 0 < κ ∧ 0 < C ∧
        ∀ (l : Filter ℕ) (p : ShiftParameters) (cs : ℕ → ℂ) (Γs : ℕ → Set ℂ)
          (S : ℕ → ShiftInterval),
          IsShiftComparisonFamily l p cs Γs S → p.E₀ = E₀ → p.η = η → p.M = M →
          p.j₀ ≤ j₀ → p.C₀ = C₀ →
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
              let β := shiftHeight c Γ s g
              let v := fun i => (shiftGreenAtZero c Γ s g i b).toReal
              let Ω := momentChain c Γ s
              let J := chainEndTime Ω
              greenReturnTime c Γ (s.m + s.lo) ε = (g.T : ℕ∞) →
              IsShiftProgression c Γ s g → HasShiftCovers c Γ s g →
              IsShiftChartFamily c Γ s g χ →
              I.Nonempty → j₂ + 2 * b ≤ g.N →
              (∀ i, i + b ≤ g.N → P (i + b) - P i ≤ D * σ ^ (1 / 2 : ℝ)) →
              (∀ i, j₁ - b ≤ i → i ≤ j₂ + b →
                δ * E ≤ P i ∧ δ * E ≤ P (g.N + 1) - P i) →
              (∃ (U : ℝ → Set ℂ) (ν : ChainDrivingKernel),
                IsChainInterpolation Ω U ∧ HasChainVariation U J ν) ∧
              (∀ (U : ℝ → Set ℂ) (ν : ChainDrivingKernel),
                let ω := chainDrivingMeasure J ν
                let Sₘ := fun q : ℝ × Base.T => momentSum c Γ s g U q.1 q.2
                let α := fun q : ℝ × Base.T => chainDirectionalLoss U s.rStar q.1 q.2
                IsChainInterpolation Ω U → HasChainVariation U J ν →
                Integrable (fun q => Sₘ q ^ 2) ω ∧
                (∫ q, Sₘ q ^ 2 ∂ω) ≤ C * θ⁻¹ ^ 3 ∧
                (∫ q, α q ∂ω) ≤ min J (C * (chainInitialRadius Ω / s.rStar)) ∧
                min J (C * (chainInitialRadius Ω / s.rStar)) ≤ C * σ ∧
                ω {q | 1 / 2 < α q} ≤ ENNReal.ofReal (C * σ) ∧
                (∀ K ∈ Icc 0 J,
                  let H := inclusionActive c Γ s g K
                  (∀ i ∈ H, ∀ j ∈ H, i ≤ j →
                    shiftLag g (j + b) < shiftLag g (i + b) + g.T) ∧
                  (∀ i ∈ H,
                    let ρ := CHeightDef.lagRadius c Γ s.x s.q s.m (shiftLag g (i + b))
                    shiftPiece c Γ s g (i + b) ⊆ U K ∧ U K ⊆ shiftPiece c Γ s g i ∧
                    a * θ * Geometry.conformalRadius (U K) (z i) ≤ ρ ∧
                    ρ ≤ Geometry.conformalRadius (U K) (z i)) ∧
                  (∀ w : ℂ, (↑(H.filter (fun i =>
                    w ∈ Geometry.hyperbolicBall (U K) (z i)
                      (ENNReal.ofReal (κ * θ)))).card : ℝ) ≤ C * L) ∧
                  ∀ ξ : Base.T, α (K, ξ) ≤ 1 / 2 →
                    Sₘ (K, ξ) ≤ C * θ⁻¹ ^ 2 * L * α (K, ξ))) ∧
              (∑ i ∈ I, (v i ^ 2 - β (i + b) ^ 2)) ≤
                C * θ⁻¹ ^ 3 * Real.sqrt σ

end Specs.YeChenExp.CInclusionLoss
