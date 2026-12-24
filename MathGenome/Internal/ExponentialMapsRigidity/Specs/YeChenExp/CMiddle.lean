import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CProgression

noncomputable section

open Filter
open scoped Topology ENNReal

namespace Specs.YeChenExp.CMiddle

open CShiftData CSpacing CEnergyDef

/-- The number of comparisons is small relative to the scale in (4.5). -/
def shift_count_limit_type : Prop :=
  ∀ (l : Filter ℕ) (p : ShiftParameters) (c : ℂ) (Γ : Set ℂ)
    (S : ℕ → ShiftInterval),
    IsShiftComparison l p c Γ S →
    Tendsto (fun n => (shiftMax p c Γ (S n) : ℝ) *
      Real.rpow (shiftSigma c Γ (S n)) (1 / 8 : ℝ) /
      Real.sqrt (shiftTheta p c Γ (S n))) l (𝓝 0)

/-- Uniform block estimates, the middle third of the retained energy, and
the short-interval scale (4.7), on a common choice of the progression. -/
def shift_middle_type : Prop :=
  ∃ ε j₀ C κ : ℝ, 0 < ε ∧ 0 < j₀ ∧ 0 < C ∧ 0 < κ ∧
    ∀ (l : Filter ℕ) (p : ShiftParameters) (c : ℂ) (Γ : Set ℂ)
      (S : ℕ → ShiftInterval),
      IsShiftComparison l p c Γ S → p.j₀ ≤ j₀ →
      ∃ g : ℕ → ShiftProgression,
        (∀ᶠ n in l,
          let s := S n
          let h := g n
          let E := shiftEnergy c Γ s
          let B := Real.rpow (shiftSigma c Γ s) (1 / 2 : ℝ)
          let P := shiftPrefixEnergy c Γ s h
          let K := shiftMax p c Γ s + 2
          let b := shiftBlock h
          let j₁ := shiftMiddleFirst c Γ s h
          let j₂ := shiftMiddleLast c Γ s h
          greenReturnTime c Γ (s.m + s.lo) ε = (h.T : ℕ∞) ∧
          IsShiftProgression c Γ s h ∧
          (∀ a e : ℕ, s.lo ≤ a → a ≤ e → e ≤ s.hi → e + 1 - a ≤ h.T →
            intervalEnergy c Γ s.x s.q s.m a e ≤ C * B) ∧
          0 ≤ E - P (h.N + 1) ∧ E - P (h.N + 1) ≤ C * B ∧
          (∀ i < h.N,
            IsSimplyConnected (shiftPiece c Γ s h (i + 1)) ∧
            Geometry.PlaneHolomorphicCover (shiftPiece c Γ s h (i + 1))
              (shiftPiece c Γ s h i \ {0}) ((Exp.f c)^[h.d]) ∧
            (Exp.f c)^[h.d] (shiftMark c s h (i + 1)) = shiftMark c s h i) ∧
          (∃ χ : ShiftCharts, IsShiftChartFamily c Γ s h χ) ∧
          (∀ k ≤ K, ∀ i, i + k * b ≤ h.N →
            P (i + k * b + 1) - P i ≤ C * (k + 1 : ℕ) * B) ∧
          (shiftMiddle c Γ s h).Nonempty ∧
          (∀ i ∈ shiftMiddle c Γ s h, K * b ≤ i ∧ i + K * b ≤ h.N) ∧
          (∀ i, j₁ - b ≤ i → i ≤ j₂ + b →
            κ * E ≤ P i ∧ κ * E ≤ P (h.N + 1) - P i) ∧
          (∀ i, j₁ - b ≤ i → i ≤ h.N →
            κ * E / B - 1 ≤ (shiftLag h i : ℝ) / h.T) ∧
          (∀ i j, j₁ - b ≤ i → i ≤ j → j ≤ h.N → j - i ≤ K * b →
            (shiftLag h j : ℝ) ≤ (1 + p.η) * shiftLag h i)) ∧
        (fun n => C * (shiftMax p c Γ (S n) + 3 : ℕ) *
          Real.rpow (shiftSigma c Γ (S n)) (1 / 2 : ℝ))
            =o[l] (fun n => shiftEnergy c Γ (S n)) ∧
        (fun n => (∑ i ∈ shiftMiddle c Γ (S n) (g n),
          shiftHeight c Γ (S n) (g n) i ^ 2) - shiftEnergy c Γ (S n) / 3)
            =o[l] (fun n => shiftEnergy c Γ (S n)) ∧
        ∀ δ : ℝ, 0 < δ → ∀ᶠ n in l,
          ∀ i, shiftMiddleFirst c Γ (S n) (g n) - shiftBlock (g n) ≤ i →
            i ≤ (g n).N →
            ((shiftMax p c Γ (S n) + 2 : ℕ) : ℝ) * (g n).T /
              (shiftLag (g n) i : ℝ) ≤ δ

/-- The shift count limit of Appendix C.4 with varying maps and boundaries. -/
def shift_count_limit_family_type : Prop :=
  ∀ (l : Filter ℕ) (p : ShiftParameters) (cs : ℕ → ℂ) (Γs : ℕ → Set ℂ)
    (S : ℕ → ShiftInterval),
    IsShiftComparisonFamily l p cs Γs S →
    Tendsto (fun n => (shiftMax p (cs n) (Γs n) (S n) : ℝ) *
      Real.rpow (shiftSigma (cs n) (Γs n) (S n)) (1 / 8 : ℝ) /
      Real.sqrt (shiftTheta p (cs n) (Γs n) (S n))) l (𝓝 0)

/-- One progression per interval for all shifts, with common constants in (4.6)–(4.7). -/
def shift_middle_family_type : Prop :=
  ∃ ε j₀ C κ : ℝ, 0 < ε ∧ 0 < j₀ ∧ 0 < C ∧ 0 < κ ∧
    ∀ (l : Filter ℕ) (p : ShiftParameters) (cs : ℕ → ℂ) (Γs : ℕ → Set ℂ)
      (S : ℕ → ShiftInterval),
      IsShiftComparisonFamily l p cs Γs S → p.j₀ ≤ j₀ →
      ∃ g : ℕ → ShiftProgression,
        (∀ᶠ n in l,
          let c := cs n
          let Γ := Γs n
          let s := S n
          let h := g n
          let E := shiftEnergy c Γ s
          let B := Real.rpow (shiftSigma c Γ s) (1 / 2 : ℝ)
          let P := shiftPrefixEnergy c Γ s h
          let K := shiftMax p c Γ s + 2
          let b := shiftBlock h
          let j₁ := shiftMiddleFirst c Γ s h
          let j₂ := shiftMiddleLast c Γ s h
          greenReturnTime c Γ (s.m + s.lo) ε = (h.T : ℕ∞) ∧
          IsShiftProgression c Γ s h ∧
          (∀ a e : ℕ, s.lo ≤ a → a ≤ e → e ≤ s.hi → e + 1 - a ≤ h.T →
            intervalEnergy c Γ s.x s.q s.m a e ≤ C * B) ∧
          0 ≤ E - P (h.N + 1) ∧ E - P (h.N + 1) ≤ C * B ∧
          (∀ i < h.N,
            IsSimplyConnected (shiftPiece c Γ s h (i + 1)) ∧
            Geometry.PlaneHolomorphicCover (shiftPiece c Γ s h (i + 1))
              (shiftPiece c Γ s h i \ {0}) ((Exp.f c)^[h.d]) ∧
            (Exp.f c)^[h.d] (shiftMark c s h (i + 1)) = shiftMark c s h i) ∧
          (∃ χ : ShiftCharts, IsShiftChartFamily c Γ s h χ) ∧
          (∀ k ≤ K, ∀ i, i + k * b ≤ h.N →
            P (i + k * b + 1) - P i ≤ C * (k + 1 : ℕ) * B) ∧
          (shiftMiddle c Γ s h).Nonempty ∧
          (∀ i ∈ shiftMiddle c Γ s h, K * b ≤ i ∧ i + K * b ≤ h.N) ∧
          (∀ i, j₁ - b ≤ i → i ≤ j₂ + b →
            κ * E ≤ P i ∧ κ * E ≤ P (h.N + 1) - P i) ∧
          (∀ i, j₁ - b ≤ i → i ≤ h.N →
            κ * E / B - 1 ≤ (shiftLag h i : ℝ) / h.T) ∧
          (∀ i j, j₁ - b ≤ i → i ≤ j → j ≤ h.N → j - i ≤ K * b →
            (shiftLag h j : ℝ) ≤ (1 + p.η) * shiftLag h i)) ∧
        (fun n => C * (shiftMax p (cs n) (Γs n) (S n) + 3 : ℕ) *
          Real.rpow (shiftSigma (cs n) (Γs n) (S n)) (1 / 2 : ℝ))
            =o[l] (fun n => shiftEnergy (cs n) (Γs n) (S n)) ∧
        (fun n => (∑ i ∈ shiftMiddle (cs n) (Γs n) (S n) (g n),
          shiftHeight (cs n) (Γs n) (S n) (g n) i ^ 2) - shiftEnergy (cs n) (Γs n) (S n) / 3)
            =o[l] (fun n => shiftEnergy (cs n) (Γs n) (S n)) ∧
        ∀ δ : ℝ, 0 < δ → ∀ᶠ n in l,
          ∀ i, shiftMiddleFirst (cs n) (Γs n) (S n) (g n) - shiftBlock (g n) ≤ i →
            i ≤ (g n).N →
            ((shiftMax p (cs n) (Γs n) (S n) + 2 : ℕ) : ℝ) * (g n).T /
              (shiftLag (g n) i : ℝ) ≤ δ

end Specs.YeChenExp.CMiddle
