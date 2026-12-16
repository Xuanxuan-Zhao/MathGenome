import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Phases.ShiftEndpoints

open Filter
open scoped BigOperators Topology

namespace ShiftLimits.ExcessSpec

/-- The difference between the joint shift average and the product of the prefix means. -/
noncomputable def excess {r : ℕ} (N : ℕ) (a : Fin r → Phase) (h : Fin r → ℤ) : ℂ :=
  Phase.mixedShiftAverage N a h - ∏ i, Phase.mean N (a i).toArithmeticSequence

/-- The normalized correlation with its first shift at zero. -/
noncomputable def centeredCorrelation {s : ℕ} (N : ℕ)
    (a : Fin (s + 1) → Phase) (h : Fin s → ℤ) : ℂ :=
  Phase.mean N fun n ↦
    (((a 0 n : ℂ) - Phase.mean N (a 0).toArithmeticSequence) / 2) *
      ∏ i, (a i.succ).zeroExtend ((n : ℤ) + h i)

def excessType := ∀ {r : ℕ}, ℕ → (Fin r → Phase) → (Fin r → ℤ) → ℂ
def centeredCorrelationType := ∀ {s : ℕ}, ℕ → (Fin (s + 1) → Phase) → (Fin s → ℤ) → ℂ

/-- A failure of factorization yields a nonzero centered limit on a fixed subfamily.
The subfamily has `s + 2` sites and its first shift is translated to zero. -/
def extraction : Prop :=
  ∀ {r : ℕ} (N : ℕ → ℕ) (a : ℕ → Fin r → Phase) (h : Fin r → ℤ),
    (∀ j, 0 < N j) → Tendsto N atTop atTop →
    Function.Injective h →
    (∀ i, Phase.RowConditions N (fun j ↦ a j i)) →
    ¬ Tendsto (fun j ↦ excess (N j) (a j) h) atTop (𝓝 0) →
    ∃ (s : ℕ) (e : Fin (s + 2) ↪ Fin r) (φ : ℕ → ℕ) (γ μ : ℂ),
      StrictMono φ ∧ γ ≠ 0 ∧ ‖μ‖ ≤ 1 ∧
      (∀ i, Phase.RowConditions (N ∘ φ) (fun j ↦ a (φ j) (e i))) ∧
      Tendsto (fun j ↦ Phase.mean (N (φ j)) (a (φ j) (e 0)).toArithmeticSequence)
        atTop (𝓝 μ) ∧
      Tendsto (fun j ↦ centeredCorrelation (s := s + 1) (N (φ j))
        (fun i ↦ a (φ j) (e i)) (fun i ↦ h (e i.succ) - h (e 0))) atTop (𝓝 γ)

end ShiftLimits.ExcessSpec
