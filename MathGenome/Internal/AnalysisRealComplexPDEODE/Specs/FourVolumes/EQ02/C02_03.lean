import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Curves
import Mathlib.Analysis.SpecialFunctions.Exp

open Set FourVolumes.EQ02
namespace Specs.FourVolumes.EQ02
universe u

def residualEstimateType : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set (ℝ × E)} {I : Set ℝ} {f : ℝ → E → E} {x y dy : ℝ → E} {L δ : ℝ},
    IsCompact I → ClassicalSolution U f I x → GraphIn U I y →
    ContinuousOn dy I → (∀ r ∈ I, HasDerivWithinAt y (dy r) I r) →
    0 ≤ L → 0 ≤ δ →
    (∀ r ∈ I, ‖f r (x r) - f r (y r)‖ ≤ L * ‖x r - y r‖) →
    (∀ r ∈ I, ‖dy r - f r (y r)‖ ≤ δ) →
    ∀ s ∈ I, ∀ t ∈ I,
      ‖x t - y t‖ ≤ Real.exp (L * |t - s|) * ‖x s - y s‖ +
        δ * (∫ v in (0 : ℝ)..|t - s|, Real.exp (L * v)) ∧
      (δ = 0 → Real.exp (-(L * |t - s|)) * ‖x s - y s‖ ≤ ‖x t - y t‖)

def residualKernelZeroType : Prop :=
  ∀ h : ℝ, (∫ v in (0 : ℝ)..h, Real.exp (0 * v)) = h

def residualKernelPosType : Prop :=
  ∀ {L : ℝ}, 0 < L → ∀ h : ℝ,
    (∫ v in (0 : ℝ)..h, Real.exp (L * v)) = (Real.exp (L * h) - 1) / L

def residualEqualityType : Prop :=
  ∀ {L : ℝ}, 0 ≤ L → ∀ s c : ℝ,
    let x := fun r : ℝ => Real.exp (L * (r - s)) * c
    let y := fun _ : ℝ => (0 : ℝ)
    let f := fun (_ : ℝ) (z : ℝ) => L * z
    ClassicalSolution univ f univ x ∧ ClassicalSolution univ f univ y ∧
    x s = c ∧ (∀ r, ‖f r (x r) - f r (y r)‖ = L * ‖x r - y r‖) ∧
    ∀ t ≥ s, ‖x t - y t‖ = Real.exp (L * |t - s|) * ‖x s - y s‖

end Specs.FourVolumes.EQ02
