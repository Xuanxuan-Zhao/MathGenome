import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.Periodic

noncomputable section
open MeasureTheory
namespace Specs.JointExpansions.AN13.Periodic

def jacksonQ (s m : ℕ) (x : Circle) : ℝ :=
  ‖∑ k ∈ Finset.range m, mode k x‖ ^ (2 * s)

def jacksonKernel (s m : ℕ) (x : Circle) : ℝ :=
  jacksonQ s m x / ∫ y, jacksonQ s m y ∂haar

def kernelType := ℕ → ℕ → Circle → ℝ

def jacksonMomentStatement : Prop :=
  ∀ (r s : ℕ), 1 ≤ r → r + 1 < 2 * s →
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m →
      0 < (∫ x, jacksonQ s m x ∂haar) ∧
      (∀ x, 0 ≤ jacksonKernel s m x) ∧
      (∫ x, jacksonKernel s m x ∂haar) = 1 ∧
      (∃ f ∈ complexTrigDegree (s * (m - 1)), ∀ x, f x = (jacksonKernel s m x : ℂ)) ∧
      (∫ x, jacksonKernel s m x * (1 + m * ‖x‖) ^ r ∂haar) ≤ C

end Specs.JointExpansions.AN13.Periodic
