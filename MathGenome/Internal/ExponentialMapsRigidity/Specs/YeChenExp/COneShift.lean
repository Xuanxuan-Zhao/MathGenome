import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CMiddle
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CShiftCompare

noncomputable section

open Filter
open scoped ENNReal Topology

namespace Specs.YeChenExp.COneShift

open CShiftData CSpacing CShiftCompare

/-- The estimates for one progression and its centered charts. -/
def OneShiftBounds (p : ShiftParameters) (c : ℂ) (Γ : Set ℂ)
    (s : ShiftInterval) (g : ShiftProgression) (χ : ShiftCharts) (κ a C : ℝ) : Prop :=
  let E := shiftEnergy c Γ s
  let σ := shiftSigma c Γ s
  let θ := shiftTheta p c Γ s
  let b := shiftBlock g
  let j₁ := shiftMiddleFirst c Γ s g
  let j₂ := shiftMiddleLast c Γ s g
  let β := shiftHeight c Γ s g
  (∀ i, i + b ≤ g.N →
    let G := Geometry.green (shiftPiece c Γ s g i) (Exp.a c g.T) (shiftMark c s g i)
    G < ⊤ ∧ β (i + b) ≤ G.toReal ∧ G.toReal ≤ C * β i) ∧
  (∀ i ≤ j₂ + b,
    let v := (shiftGreenAtZero c Γ s g i b).toReal
    let K := shiftPoissonKernel c Γ s g χ i
    ENNReal.ofReal (a * E) ≤ shiftGreen c Γ s g i b ∧
    ‖shiftDiskPoint c s g χ i‖ ≤ 1 - a * θ ∧
    a * θ ≤ K ∧ K ≤ C / θ ∧
    |v / β i - K| ≤ C * σ / θ ^ 2 ∧
    a * θ * β i ≤ v ∧ v ≤ C * β i / θ ∧ v ≤ 1) ∧
  ∀ i, j₁ - b ≤ i → i ≤ j₂ + b →
    let e := shiftRadiusRatio c Γ s g i b
    let B := ∑ j ∈ Finset.range i, β (j + b) ^ 2
    κ / 2 * E ≤ B ∧
    1 - e ≤ Real.exp (-a * B) ∧ a * θ ≤ e

/-- Single-block estimates (4.9), (4.10) and (4.12) in the comparison regime.
The inputs on the prefix energy are the block and middle-third bounds of C.4.
The conclusion is uniform over the admissible progressions and their charts. -/
def one_shift_type : Prop :=
  ∀ ε κ D : ℝ, 0 < ε → 0 < κ → 0 < D →
    ∃ j₀ : ℝ, 0 < j₀ ∧ ∀ E₀ : ℝ, 1 ≤ E₀ →
      ∃ a C : ℝ, 0 < a ∧ 0 < C ∧
        ∀ (l : Filter ℕ) (p : ShiftParameters) (c : ℂ) (Γ : Set ℂ)
          (S : ℕ → ShiftInterval),
          IsShiftComparison l p c Γ S → p.E₀ = E₀ → p.j₀ ≤ j₀ →
          ∀ᶠ n in l,
            let s := S n
            let E := shiftEnergy c Γ s
            let σ := shiftSigma c Γ s
            ∀ (g : ShiftProgression) (χ : ShiftCharts),
              let b := shiftBlock g
              let j₁ := shiftMiddleFirst c Γ s g
              let j₂ := shiftMiddleLast c Γ s g
              let P := shiftPrefixEnergy c Γ s g
              greenReturnTime c Γ (s.m + s.lo) ε = (g.T : ℕ∞) →
              IsShiftProgression c Γ s g → HasShiftCovers c Γ s g →
              IsShiftChartFamily c Γ s g χ →
              (shiftMiddle c Γ s g).Nonempty →
              j₂ + 2 * b ≤ g.N →
              (∀ i, i + b ≤ g.N → P (i + b) - P i ≤ D * σ ^ (1 / 2 : ℝ)) →
              (∀ i, j₁ - b ≤ i → i ≤ j₂ + b →
                κ * E ≤ P i ∧ κ * E ≤ P (g.N + 1) - P i) →
              OneShiftBounds p c Γ s g χ κ a C

/-- The single-block bounds on the same progression as the middle-third
estimates, with constants independent of the comparison parameter A. -/
def one_shift_middle_type : Prop :=
  ∃ ε κ j₀ : ℝ, 0 < ε ∧ 0 < κ ∧ 0 < j₀ ∧
    ∀ E₀ : ℝ, 1 ≤ E₀ →
      ∃ a C : ℝ, 0 < a ∧ 0 < C ∧
        ∀ (l : Filter ℕ) (p : ShiftParameters) (c : ℂ) (Γ : Set ℂ)
          (S : ℕ → ShiftInterval),
          IsShiftComparison l p c Γ S → p.E₀ = E₀ → p.j₀ ≤ j₀ →
          ∃ g : ℕ → ShiftProgression,
            (∀ᶠ n in l,
              let s := S n
              let h := g n
              let b := shiftBlock h
              let K := shiftMax p c Γ s + 2
              let j₁ := shiftMiddleFirst c Γ s h
              let j₂ := shiftMiddleLast c Γ s h
              greenReturnTime c Γ (s.m + s.lo) ε = (h.T : ℕ∞) ∧
              IsShiftProgression c Γ s h ∧ HasShiftCovers c Γ s h ∧
              (shiftMiddle c Γ s h).Nonempty ∧
              (∀ i ∈ shiftMiddle c Γ s h, K * b ≤ i ∧ i + K * b ≤ h.N) ∧
              (∀ i j, j₁ - b ≤ i → i ≤ j → j ≤ h.N → j - i ≤ K * b →
                (shiftLag h j : ℝ) ≤ (1 + p.η) * shiftLag h i) ∧
              (∃ χ : ShiftCharts, IsShiftChartFamily c Γ s h χ ∧
                OneShiftBounds p c Γ s h χ κ a C)) ∧
            (fun n => (∑ i ∈ shiftMiddle c Γ (S n) (g n),
              shiftHeight c Γ (S n) (g n) i ^ 2) - shiftEnergy c Γ (S n) / 3)
                =o[l] (fun n => shiftEnergy c Γ (S n))

/-- Single-block bounds for all allowed progressions and charts in the family. -/
def one_shift_family_type : Prop :=
  ∀ ε κ D : ℝ, 0 < ε → 0 < κ → 0 < D →
    ∃ j₀ : ℝ, 0 < j₀ ∧ ∀ E₀ : ℝ, 1 ≤ E₀ →
      ∃ a C : ℝ, 0 < a ∧ 0 < C ∧
        ∀ (l : Filter ℕ) (p : ShiftParameters) (cs : ℕ → ℂ) (Γs : ℕ → Set ℂ)
          (S : ℕ → ShiftInterval),
          IsShiftComparisonFamily l p cs Γs S → p.E₀ = E₀ → p.j₀ ≤ j₀ →
          ∀ᶠ n in l,
            let c := cs n
            let Γ := Γs n
            let s := S n
            let E := shiftEnergy c Γ s
            let σ := shiftSigma c Γ s
            ∀ (g : ShiftProgression) (χ : ShiftCharts),
              let b := shiftBlock g
              let j₁ := shiftMiddleFirst c Γ s g
              let j₂ := shiftMiddleLast c Γ s g
              let P := shiftPrefixEnergy c Γ s g
              greenReturnTime c Γ (s.m + s.lo) ε = (g.T : ℕ∞) →
              IsShiftProgression c Γ s g → HasShiftCovers c Γ s g →
              IsShiftChartFamily c Γ s g χ →
              (shiftMiddle c Γ s g).Nonempty →
              j₂ + 2 * b ≤ g.N →
              (∀ i, i + b ≤ g.N → P (i + b) - P i ≤ D * σ ^ (1 / 2 : ℝ)) →
              (∀ i, j₁ - b ≤ i → i ≤ j₂ + b →
                κ * E ≤ P i ∧ κ * E ≤ P (g.N + 1) - P i) →
              OneShiftBounds p c Γ s g χ κ a C

/-- The single-block bounds on a common choice of middle-third progressions
for the varying intervals. -/
def one_shift_middle_family_type : Prop :=
  ∃ ε κ j₀ : ℝ, 0 < ε ∧ 0 < κ ∧ 0 < j₀ ∧
    ∀ E₀ : ℝ, 1 ≤ E₀ →
      ∃ a C : ℝ, 0 < a ∧ 0 < C ∧
        ∀ (l : Filter ℕ) (p : ShiftParameters) (cs : ℕ → ℂ) (Γs : ℕ → Set ℂ)
          (S : ℕ → ShiftInterval),
          IsShiftComparisonFamily l p cs Γs S → p.E₀ = E₀ → p.j₀ ≤ j₀ →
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
                OneShiftBounds p c Γ s h χ κ a C)) ∧
            (fun n => (∑ i ∈ shiftMiddle (cs n) (Γs n) (S n) (g n),
              shiftHeight (cs n) (Γs n) (S n) (g n) i ^ 2) - shiftEnergy (cs n) (Γs n) (S n) / 3)
                =o[l] (fun n => shiftEnergy (cs n) (Γs n) (S n))

end Specs.YeChenExp.COneShift
