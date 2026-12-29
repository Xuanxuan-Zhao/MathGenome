import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open Set

def Specs.JointExpansions.AN15.firstDerivative : Prop :=
  ∀ {A B σ L : ℝ} {φ : ℝ → ℝ} {a : ℝ → ℂ},
    A ≤ B → 0 < σ → 0 < L →
    ContDiffOn ℝ 2 φ (Icc A B) → ContDiffOn ℝ 1 a (Icc A B) →
    (∀ x ∈ Icc A B, σ ≤ |derivWithin φ (Icc A B) x|) →
    (MonotoneOn (derivWithin φ (Icc A B)) (Icc A B) ∨
      AntitoneOn (derivWithin φ (Icc A B)) (Icc A B)) →
    ‖∫ x in A..B, Complex.exp (Complex.I * L * φ x) * a x‖ ≤
      (4 * sSup ((fun x => ‖a x‖) '' Icc A B) +
       ∫ x in A..B, ‖derivWithin a (Icc A B) x‖) / (L * σ)
