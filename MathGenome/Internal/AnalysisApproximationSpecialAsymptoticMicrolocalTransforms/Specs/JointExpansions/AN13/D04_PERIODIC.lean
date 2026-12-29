import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.AliasPower

namespace Specs.JointExpansions.AN13.Periodic

/-- The integral uses Haar probability on the circle of period 2π. -/
def periodicErrorType : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ (f : C(Circle, ℂ)) (a : ℤ → ℂ),
    Summable (fun k => ‖a k‖) →
    (∀ x, HasSum (fun k => a k * mode k x) (f x)) →
    sampleMean n f - (∫ x, f x ∂haar) =
      (∑' l : NonzeroFreq, a (l.val * (n : ℤ))) ∧
    ∀ s : ℝ, 1 / 2 < s → Summable (energyTerm s a) →
      ‖sampleMean n f - (∫ x, f x ∂haar)‖ ≤
        (n : ℝ) ^ (-s) * Real.sqrt (2 * ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ (-(2 * s))) *
          Real.sqrt (∑' k, energyTerm s a k)

/-- Matching lower bound on the unit sphere for every sample count. -/
def periodicSharpType : Prop :=
  ∀ s : ℝ, 1 / 2 < s → ∀ n : ℕ, 1 ≤ n →
    ∃ (f : C(Circle, ℂ)) (a : ℤ → ℂ), Summable (fun k => ‖a k‖) ∧
      (∀ x, HasSum (fun k => a k * mode k x) (f x)) ∧
      HasSum (energyTerm s a) 1 ∧
      ‖sampleMean n f - (∫ x, f x ∂haar)‖ = Real.sqrt 2 * (n : ℝ) ^ (-s)

/-- Restriction of a holomorphic extension to the closed strip suffices. -/
def periodicStripType : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ (f : C(Circle, ℂ)) (F : ℂ → ℂ) (ρ M : ℝ), 0 < ρ →
    (∀ x : ℝ, F x = f x) →
    DifferentiableOn ℂ F {z | |z.im| ≤ ρ} →
    (∀ z : ℂ, |z.im| ≤ ρ → F (z + ↑(2 * Real.pi)) = F z) →
    (∀ z : ℂ, |z.im| = ρ → ‖F z‖ ≤ M) →
    ‖sampleMean n f - (∫ x, f x ∂haar)‖ ≤ 2 * M / (Real.exp (ρ * n) - 1)

end Specs.JointExpansions.AN13.Periodic
