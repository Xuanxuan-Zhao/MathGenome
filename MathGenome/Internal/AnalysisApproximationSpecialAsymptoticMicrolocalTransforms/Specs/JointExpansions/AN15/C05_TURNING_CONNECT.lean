import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.C05_TURNING_NORMAL_FORM
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.AiryPerturb

open Set
open scoped Real
namespace JointExpansions.AN15
open Airy Airy.Green

def TurningConnection (q : ℝ → ℝ) (a l r : ℝ) (R : ℝ → ℝ) : Prop :=
  let z := turningCoordinate q a
  let μ := fun x => deriv z x ^ (-(1/2) : ℝ)
  ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
    ∃ A B : ℝ → ℝ → ℝ × ℝ,
    (∀ h : ℝ, 0 < h → h < δ →
      let L := z l * h ^ (-(2/3) : ℝ)
      let U := z r * h ^ (-(2/3) : ℝ)
      let F := fun s (v : ℝ × ℝ) =>
        (v.2, (s + h ^ (4/3 : ℝ) * R (h ^ (2/3 : ℝ) * s)) * v.1)
      ODE.SolvesIVP L U U F (AiReal U, deriv AiReal U) (A h) ∧
      ODE.SolvesIVP L U L F (BiReal L, deriv BiReal L) (B h) ∧
      (∀ s ∈ Icc L U,
        |(A h s).1 - AiReal s| ≤ C*h*(m s/E s) ∧
        |(A h s).2 - deriv AiReal s| ≤ C*h*(n s/E s) ∧
        |(B h s).1 - BiReal s| ≤ C*h*(m s*E s) ∧
        |(B h s).2 - deriv BiReal s| ≤ C*h*(n s*E s)) ∧
      (A h 0).1 * (B h 0).2 - (A h 0).2 * (B h 0).1 ≠ 0) ∧
    ∀ b ∈ Icc l r, b ≠ a →
      ∃ D η : ℝ, 0 < D ∧ 0 < η ∧ η ≤ δ ∧ ∀ h : ℝ, 0 < h → h < η →
      ∀ x ∈ Icc l r,
        let s := z x * h ^ (-(2/3) : ℝ)
        let u := μ x * (A h s).1
        let v := μ x * (B h s).1
        let S := |(∫ t in a..x, Real.sqrt |q t|)|
        let P := h ^ (1/6 : ℝ) * |q x| ^ (-(1/4) : ℝ)
        (a < b → b ≤ x →
          |2 * Real.sqrt π * u - P * Real.exp (-(S/h))| ≤ D*h*(P * Real.exp (-(S/h))) ∧
          |Real.sqrt π * v - P * Real.exp (S/h)| ≤ D*h*(P * Real.exp (S/h))) ∧
        (b < a → x ≤ b →
          |Real.sqrt π * u - P * Real.sin (S/h + π/4)| ≤ D*h*P ∧
          |Real.sqrt π * v - P * Real.cos (S/h + π/4)| ≤ D*h*P)

def TurningConnectionOnChartStatement : Prop :=
  ∀ (q : ℝ → ℝ) (a l r : ℝ) (R : ℝ → ℝ), l < a → a < r →
    let z := turningCoordinate q a
    z a = 0 → StrictMonoOn z (Icc l r) → ContinuousOn R (z '' Icc l r) →
    (∀ x ∈ Icc l r, ContDiffAt ℝ 4 z x ∧ 0 < deriv z x ∧ z x * deriv z x ^ 2 = q x) →
    TurningConnection q a l r R

def TurningConnectStatement : Prop :=
  ∀ (q : ℝ → ℝ) (a : ℝ), ContDiffAt ℝ 5 q a → q a = 0 → 0 < deriv q a →
    let z := turningCoordinate q a
    let μ := fun x => deriv z x ^ (-(1/2) : ℝ)
    ∃ (l r : ℝ) (R : ℝ → ℝ), l < a ∧ a < r ∧ z a = 0 ∧
      StrictMonoOn z (Icc l r) ∧ ContinuousOn R (z '' Icc l r) ∧
      (∀ x ∈ Icc l r, ContDiffAt ℝ 4 z x ∧ 0 < deriv z x ∧
        z x * deriv z x ^ 2 = q x ∧
        R (z x) = -deriv (deriv μ) x / (μ x * deriv z x ^ 2)) ∧
      TurningConnection q a l r R

end JointExpansions.AN15
