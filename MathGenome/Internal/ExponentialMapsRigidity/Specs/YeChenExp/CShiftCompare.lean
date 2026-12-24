import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CShiftData

noncomputable section

open Filter
open scoped ENNReal

namespace Specs.YeChenExp.CShiftCompare

open CShiftData

/-- The successive universal coverings with the prescribed marked lifts. -/
def HasShiftCovers (c : ℂ) (Γ : Set ℂ) (s : ShiftInterval) (g : ShiftProgression) : Prop :=
  ∀ i < g.N,
    IsSimplyConnected (shiftPiece c Γ s g (i + 1)) ∧
    Geometry.PlaneHolomorphicCover (shiftPiece c Γ s g (i + 1))
      (shiftPiece c Γ s g i \ {0}) ((Exp.f c)^[g.d]) ∧
    (Exp.f c)^[g.d] (shiftMark c s g (i + 1)) = shiftMark c s g i

/-- The estimates for every available comparison shift, uniformly over the
progression and the starting index. The threshold is a fixed positive multiple
of the total energy. The upper bound by `ε` expresses uniform convergence to
zero above this threshold, and `shiftGreen` includes poles and the terminal zero. -/
def shift_compare_type : Prop :=
  ∃ gain loss : ℝ, 0 < gain ∧ 0 < loss ∧
    ∀ (l : Filter ℕ) (p : ShiftParameters) (c : ℂ) (Γ : Set ℂ)
      (S : ℕ → ShiftInterval), IsShiftComparison l p c Γ S →
      ∀ a : ℝ, 0 < a → ∃ C : ℝ, 0 < C ∧
        ∀ ε : ℝ, 0 < ε → ∀ᶠ n in l,
          let s := S n
          ∀ g : ShiftProgression, IsShiftProgression c Γ s g → HasShiftCovers c Γ s g →
            ∀ k : ℕ, 1 ≤ k → k ≤ shiftMax p c Γ s →
              let Q := shiftOffset g k
              ∀ i : ℕ, i + Q ≤ g.N →
                let v := (shiftGreenAtZero c Γ s g i Q).toReal
                let e := shiftRadiusRatio c Γ s g i Q
                let Y := shiftGreen c Γ s g i Q
                let Y' := shiftGreen c Γ s g (i + 1) Q
                let β := shiftHeight c Γ s g i
                let β' := shiftHeight c Γ s g (i + Q)
                β' ≤ v ∧ 0 < e ∧ e ≤ 1 ∧
                Y' + ENNReal.ofReal (loss * β * min v 1) ≤ Y ∧
                Y' + ENNReal.ofReal (loss * β * β') ≤
                  Y' + ENNReal.ofReal (loss * β * min v 1) ∧
                (ENNReal.ofReal (a * shiftEnergy c Γ s) ≤ Y →
                  v ≤ C * β / shiftTheta p c Γ s ∧ v ≤ ε) ∧
                (i + Q < g.N → v ≤ 1 →
                  shiftRadiusRatio c Γ s g (i + 1) Q - e ≥ gain * (1 - e) * β' ^ 2)

/-- Shift comparisons for varying maps and boundaries. The height coefficient
depends only on the lower bound parameter `a`. -/
def shift_compare_family_type : Prop :=
  ∃ gain loss : ℝ, 0 < gain ∧ 0 < loss ∧
    ∀ a : ℝ, 0 < a → ∃ C : ℝ, 0 < C ∧
      ∀ (l : Filter ℕ) (p : ShiftParameters) (cs : ℕ → ℂ) (Γs : ℕ → Set ℂ)
        (S : ℕ → ShiftInterval), IsShiftComparisonFamily l p cs Γs S →
        ∀ ε : ℝ, 0 < ε → ∀ᶠ n in l,
          let c := cs n
          let Γ := Γs n
          let s := S n
          ∀ g : ShiftProgression, IsShiftProgression c Γ s g → HasShiftCovers c Γ s g →
            ∀ k : ℕ, 1 ≤ k → k ≤ shiftMax p c Γ s →
              let Q := shiftOffset g k
              ∀ i : ℕ, i + Q ≤ g.N →
                let v := (shiftGreenAtZero c Γ s g i Q).toReal
                let e := shiftRadiusRatio c Γ s g i Q
                let Y := shiftGreen c Γ s g i Q
                let Y' := shiftGreen c Γ s g (i + 1) Q
                let β := shiftHeight c Γ s g i
                let β' := shiftHeight c Γ s g (i + Q)
                β' ≤ v ∧ 0 < e ∧ e ≤ 1 ∧
                Y' + ENNReal.ofReal (loss * β * min v 1) ≤ Y ∧
                Y' + ENNReal.ofReal (loss * β * β') ≤
                  Y' + ENNReal.ofReal (loss * β * min v 1) ∧
                (ENNReal.ofReal (a * shiftEnergy c Γ s) ≤ Y →
                  v ≤ C * β / shiftTheta p c Γ s ∧ v ≤ ε) ∧
                (i + Q < g.N → v ≤ 1 →
                  shiftRadiusRatio c Γ s g (i + 1) Q - e ≥ gain * (1 - e) * β' ^ 2)

end Specs.YeChenExp.CShiftCompare
