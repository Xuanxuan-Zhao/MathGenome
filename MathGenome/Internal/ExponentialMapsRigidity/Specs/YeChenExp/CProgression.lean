import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CShiftData
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CSpacing

noncomputable section

open Filter Function
open scoped ENNReal

namespace Specs.YeChenExp.CProgression

open CShiftData CSpacing CEnergyDef CPuzzleDef

/-- The finite progression of retained active lags, with uniform block and
discarded-energy estimates, as used in the repeated-shift comparison. -/
def shift_progression_type : Prop :=
  ∃ ε j₀ : ℝ, 0 < ε ∧ 0 < j₀ ∧
    ∃ C : ℝ, 0 < C ∧
      ∀ (l : Filter ℕ) (p : ShiftParameters) (c : ℂ) (Γ : Set ℂ)
        (S : ℕ → ShiftInterval),
        IsShiftComparison l p c Γ S → p.j₀ ≤ j₀ →
        ∃ g : ℕ → ShiftProgression,
          (∀ᶠ n in l,
            let s := S n
            let h := g n
            greenReturnTime c Γ (s.m + s.lo) ε = (h.T : ℕ∞) ∧
            IsShiftProgression c Γ s h ∧
            ε / 2 ≤ (Geometry.green (centralPiece c Γ (s.m + s.hi)) 0
              (Exp.a c h.T)).toReal ∧
            Exp.a c h.T ∈ centralPiece c Γ (s.m + s.hi) ∧
            (∀ t ∈ Finset.Icc (s.lo + 2 * h.T) s.hi,
              PuzzlePeriod c Γ (s.m + t) h.T) ∧
            (∀ b e : ℕ, s.lo ≤ b → b ≤ e → e ≤ s.hi → e + 1 - b ≤ h.T →
              intervalEnergy c Γ s.x s.q s.m b e ≤
                C * Real.rpow (shiftSigma c Γ s) (1 / 2 : ℝ)) ∧
            0 ≤ shiftEnergy c Γ s - shiftPrefixEnergy c Γ s h (h.N + 1) ∧
            shiftEnergy c Γ s - shiftPrefixEnergy c Γ s h (h.N + 1) ≤
              C * Real.rpow (shiftSigma c Γ s) (1 / 2 : ℝ) ∧
            (∀ i < h.N,
              IsSimplyConnected (shiftPiece c Γ s h (i + 1)) ∧
              Geometry.PlaneHolomorphicCover (shiftPiece c Γ s h (i + 1))
                (shiftPiece c Γ s h i \ {0}) ((Exp.f c)^[h.d]) ∧
              (Exp.f c)^[h.d] (shiftMark c s h (i + 1)) = shiftMark c s h i) ∧
            ∃ χ : ShiftCharts, IsShiftChartFamily c Γ s h χ) ∧
          Asymptotics.IsLittleO l
            (fun n => shiftEnergy c Γ (S n) -
              shiftPrefixEnergy c Γ (S n) (g n) ((g n).N + 1))
            (fun n => shiftEnergy c Γ (S n))

/-- Progressions and centered charts for the varying intervals of (4.5)–(4.6). -/
def shift_progression_family_type : Prop :=
  ∃ ε j₀ : ℝ, 0 < ε ∧ 0 < j₀ ∧
    ∃ C : ℝ, 0 < C ∧
      ∀ (l : Filter ℕ) (p : ShiftParameters) (cs : ℕ → ℂ) (Γs : ℕ → Set ℂ)
        (S : ℕ → ShiftInterval),
        IsShiftComparisonFamily l p cs Γs S → p.j₀ ≤ j₀ →
        ∃ g : ℕ → ShiftProgression,
          (∀ᶠ n in l,
            let c := cs n
            let Γ := Γs n
            let s := S n
            let h := g n
            greenReturnTime c Γ (s.m + s.lo) ε = (h.T : ℕ∞) ∧
            IsShiftProgression c Γ s h ∧
            ε / 2 ≤ (Geometry.green (centralPiece c Γ (s.m + s.hi)) 0
              (Exp.a c h.T)).toReal ∧
            Exp.a c h.T ∈ centralPiece c Γ (s.m + s.hi) ∧
            (∀ t ∈ Finset.Icc (s.lo + 2 * h.T) s.hi,
              PuzzlePeriod c Γ (s.m + t) h.T) ∧
            (∀ b e : ℕ, s.lo ≤ b → b ≤ e → e ≤ s.hi → e + 1 - b ≤ h.T →
              intervalEnergy c Γ s.x s.q s.m b e ≤
                C * Real.rpow (shiftSigma c Γ s) (1 / 2 : ℝ)) ∧
            0 ≤ shiftEnergy c Γ s - shiftPrefixEnergy c Γ s h (h.N + 1) ∧
            shiftEnergy c Γ s - shiftPrefixEnergy c Γ s h (h.N + 1) ≤
              C * Real.rpow (shiftSigma c Γ s) (1 / 2 : ℝ) ∧
            (∀ i < h.N,
              IsSimplyConnected (shiftPiece c Γ s h (i + 1)) ∧
              Geometry.PlaneHolomorphicCover (shiftPiece c Γ s h (i + 1))
                (shiftPiece c Γ s h i \ {0}) ((Exp.f c)^[h.d]) ∧
              (Exp.f c)^[h.d] (shiftMark c s h (i + 1)) = shiftMark c s h i) ∧
            ∃ χ : ShiftCharts, IsShiftChartFamily c Γ s h χ) ∧
          Asymptotics.IsLittleO l
            (fun n => shiftEnergy (cs n) (Γs n) (S n) -
              shiftPrefixEnergy (cs n) (Γs n) (S n) (g n) ((g n).N + 1))
            (fun n => shiftEnergy (cs n) (Γs n) (S n))

end Specs.YeChenExp.CProgression
