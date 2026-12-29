import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.Periodic

noncomputable section
namespace Specs.JointExpansions.AN13.Periodic

def sampleMean (n : ℕ) (f : Circle → ℂ) : ℂ :=
  (n : ℂ)⁻¹ * ∑ j ∈ Finset.range n, f ((2 * Real.pi * j / n : ℝ) : Circle)

def sampleMeanType := ℕ → (Circle → ℂ) → ℂ

def aliasingType : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (a : ℤ → ℂ) (f : Circle → ℂ),
    Summable (fun k => ‖a k‖) →
    (∀ x, HasSum (fun k => a k * mode k x) (f x)) →
    sampleMean n f - (∫ x, f x ∂haar) =
      ∑' l : {l : ℤ // l ≠ 0}, a (l.val * (n : ℤ))

end Specs.JointExpansions.AN13.Periodic
