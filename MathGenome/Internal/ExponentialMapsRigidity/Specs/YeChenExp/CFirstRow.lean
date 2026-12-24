import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CMomentDef
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.COneShift

noncomputable section

open Filter
open scoped ENNReal

namespace Specs.YeChenExp.CFirstRow

open CShiftData CSpacing CShiftCompare COneShift CMomentDef CEnergyDef

/-- The multiplicity of the first row includes the pole's index. The square sum
uses positive separations and truncates the extended Green value before taking
its real part. -/
abbrev FirstRowBounds (p : ShiftParameters) (c : ℂ) (Γ : Set ℂ)
    (s : ShiftInterval) (g : ShiftProgression) (κ₀ C : ℝ) : Prop := by
  classical
  exact
    let b := shiftBlock g
    let j₁ := shiftMiddleFirst c Γ s g
    let V := shiftPiece c Γ s g j₁
    let z := shiftPoint c s g
    let θ := shiftTheta p c Γ s
    let L := shiftLog p c Γ s
    (∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∀ w : ℂ,
      (↑((Finset.range (b + 1)).filter (fun k =>
        w ∈ Geometry.hyperbolicBall V (z (j₁ - k))
          (ENNReal.ofReal (κ * θ)))).card : ℝ) ≤ C * L) ∧
    (∑ k ∈ Finset.Icc 1 b,
      (min (momentLagGreen c Γ s g j₁ k) (ENNReal.ofReal L)).toReal ^ 2)
      ≤ C * (L ^ 3 + θ⁻¹ ^ 2 * L)

/-- The first-row estimate from the short lag interval and the lower radius
ratio, the respective inputs from (4.7) and (4.12). -/
def first_row_type : Prop :=
  ∀ a : ℝ, 0 < a → ∃ κ₀ : ℝ, 0 < κ₀ ∧
    ∀ M : ℝ, 1 ≤ M → ∃ C : ℝ, 0 < C ∧
      ∀ (p : ShiftParameters) (c : ℂ) (Γ : Set ℂ) (s : ShiftInterval)
        (g : ShiftProgression),
        let b := shiftBlock g
        let j₁ := shiftMiddleFirst c Γ s g
        let θ := shiftTheta p c Γ s
        p.M = M → 0 < p.η → Real.exp 1 ≤ p.C₀ → 0 < θ → θ ≤ 1 →
        EnergyInterval c Γ s.x s.q s.m s.lo s.hi s.rStar →
        ShortIntervalMultiplicityBound c Γ s.x s.q s.m s.lo s.hi p.η p.M →
        IsShiftProgression c Γ s g → (shiftMiddle c Γ s g).Nonempty →
        b ≤ j₁ → j₁ + b ≤ g.N →
        (shiftLag g (j₁ + b) : ℝ) ≤ (1 + p.η) * shiftLag g j₁ →
        (∀ i, j₁ - b ≤ i → i ≤ j₁ → a * θ ≤ shiftRadiusRatio c Γ s g i b) →
        FirstRowBounds p c Γ s g κ₀ C

/-- The first-row estimates on the same progression as the middle-third and
single-shift estimates. The constants are independent of the number of shifts
to be compared. -/
def first_row_middle_type : Prop :=
  ∃ ε δ j₀ : ℝ, 0 < ε ∧ 0 < δ ∧ 0 < j₀ ∧
    ∀ E₀ M : ℝ, 1 ≤ E₀ → 1 ≤ M →
      ∃ a Cshift κ₀ C : ℝ, 0 < a ∧ 0 < Cshift ∧ 0 < κ₀ ∧ 0 < C ∧
        ∀ (l : Filter ℕ) (p : ShiftParameters) (c : ℂ) (Γ : Set ℂ)
          (S : ℕ → ShiftInterval),
          IsShiftComparison l p c Γ S → p.E₀ = E₀ → p.M = M → p.j₀ ≤ j₀ →
          ∃ g : ℕ → ShiftProgression,
            (∀ᶠ n in l,
              let s := S n
              let h := g n
              let b := shiftBlock h
              let K := shiftMax p c Γ s + 2
              let j₁ := shiftMiddleFirst c Γ s h
              greenReturnTime c Γ (s.m + s.lo) ε = (h.T : ℕ∞) ∧
              IsShiftProgression c Γ s h ∧ HasShiftCovers c Γ s h ∧
              (shiftMiddle c Γ s h).Nonempty ∧
              (∀ i ∈ shiftMiddle c Γ s h, K * b ≤ i ∧ i + K * b ≤ h.N) ∧
              (∀ i j, j₁ - b ≤ i → i ≤ j → j ≤ h.N → j - i ≤ K * b →
                (shiftLag h j : ℝ) ≤ (1 + p.η) * shiftLag h i) ∧
              (∃ χ : ShiftCharts, IsShiftChartFamily c Γ s h χ ∧
                OneShiftBounds p c Γ s h χ δ a Cshift) ∧
              FirstRowBounds p c Γ s h κ₀ C) ∧
            (fun n => (∑ i ∈ shiftMiddle c Γ (S n) (g n),
              shiftHeight c Γ (S n) (g n) i ^ 2) - shiftEnergy c Γ (S n) / 3)
                =o[l] (fun n => shiftEnergy c Γ (S n))

/-- The first-row estimate on the middle-third progressions of a varying family. -/
def first_row_middle_family_type : Prop :=
  ∃ ε δ j₀ : ℝ, 0 < ε ∧ 0 < δ ∧ 0 < j₀ ∧
    ∀ E₀ M : ℝ, 1 ≤ E₀ → 1 ≤ M →
      ∃ a Cshift κ₀ C : ℝ, 0 < a ∧ 0 < Cshift ∧ 0 < κ₀ ∧ 0 < C ∧
        ∀ (l : Filter ℕ) (p : ShiftParameters) (cs : ℕ → ℂ) (Γs : ℕ → Set ℂ)
          (S : ℕ → ShiftInterval),
          IsShiftComparisonFamily l p cs Γs S → p.E₀ = E₀ → p.M = M → p.j₀ ≤ j₀ →
          ∃ g : ℕ → ShiftProgression,
            (∀ᶠ n in l,
              let c := cs n
              let Γ := Γs n
              let s := S n
              let h := g n
              let b := shiftBlock h
              let K := shiftMax p c Γ s + 2
              let j₁ := shiftMiddleFirst c Γ s h
              greenReturnTime c Γ (s.m + s.lo) ε = (h.T : ℕ∞) ∧
              IsShiftProgression c Γ s h ∧ HasShiftCovers c Γ s h ∧
              (shiftMiddle c Γ s h).Nonempty ∧
              (∀ i ∈ shiftMiddle c Γ s h, K * b ≤ i ∧ i + K * b ≤ h.N) ∧
              (∀ i j, j₁ - b ≤ i → i ≤ j → j ≤ h.N → j - i ≤ K * b →
                (shiftLag h j : ℝ) ≤ (1 + p.η) * shiftLag h i) ∧
              (∃ χ : ShiftCharts, IsShiftChartFamily c Γ s h χ ∧
                OneShiftBounds p c Γ s h χ δ a Cshift) ∧
              FirstRowBounds p c Γ s h κ₀ C) ∧
            (fun n => (∑ i ∈ shiftMiddle (cs n) (Γs n) (S n) (g n),
              shiftHeight (cs n) (Γs n) (S n) (g n) i ^ 2) - shiftEnergy (cs n) (Γs n) (S n) / 3)
                =o[l] (fun n => shiftEnergy (cs n) (Γs n) (S n))

end Specs.YeChenExp.CFirstRow
