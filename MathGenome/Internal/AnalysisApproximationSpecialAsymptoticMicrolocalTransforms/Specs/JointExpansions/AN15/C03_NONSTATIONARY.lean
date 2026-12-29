import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.TransportIBP

open MeasureTheory
open scoped ContDiff
namespace JointExpansions.AN15
open Transport

def expectedNonstationary : Prop :=
  ∀ {d : ℕ} (φ a : Space d → ℂ), ContDiff ℝ ∞ a → HasCompactSupport a →
    (∀ x ∈ tsupport a, NearSmooth φ x ∧ 0 ≤ (φ x).im ∧ 0 < energy φ x) →
    ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 1 ≤ r →
      ‖∫ x, Complex.exp (Complex.I * r * φ x) * a x‖ ≤ C * (r ^ n)⁻¹

def expectedNonstationaryUniform : Prop :=
  ∀ {d : ℕ} (K : Set (Space d)), IsCompact K →
    ∀ (n : ℕ) (c B : ℝ), 0 < c → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (φ a : Space d → ℂ), ContDiff ℝ ∞ a → tsupport a ⊆ K →
      (∀ x ∈ tsupport a, NearSmooth φ x ∧ 0 ≤ (φ x).im ∧ c ^ 2 ≤ energy φ x ∧
        (∀ j, jetBound B x n (partialD j φ)) ∧ jetBound B x n a) →
      ∀ r : ℝ, 1 ≤ r →
        ‖∫ x, Complex.exp (Complex.I * r * φ x) * a x‖ ≤ C * (r ^ n)⁻¹

end JointExpansions.AN15
