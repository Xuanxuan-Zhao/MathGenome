import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.QuadraticData
import Mathlib.Analysis.Calculus.ContDiff.Defs

open MeasureTheory
open scoped ContDiff
namespace JointExpansions.AN15.FourierMoments.Expected
open JointExpansions.AN19

def absoluteMoment : Prop :=
  ∀ {d : ℕ} (b : E d → ℂ), ContDiff ℝ ∞ b → HasCompactSupport b →
    ∀ k : ℕ, Integrable (fun ξ => ‖ξ‖ ^ k * ‖fourier b ξ‖)

def momentBound : Prop :=
  ∀ {d : ℕ} (K : Set (E d)), IsCompact K → ∀ k : ℕ,
    ∃ (m : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (b : E d → ℂ), ContDiff ℝ ∞ b →
      tsupport b ⊆ K → ∀ B : ℝ, 0 ≤ B →
      (∀ i ≤ m, ∀ x ∈ K, ‖iteratedFDeriv ℝ i b x‖ ≤ B) →
      (∫ ξ, ‖ξ‖ ^ k * ‖fourier b ξ‖) ≤ C * B

def coefficient : Prop :=
  ∀ {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ), H.IsSymm → IsUnit H.det →
    ∀ (b : E d → ℂ), ContDiff ℝ ∞ b → HasCompactSupport b → ∀ j : ℕ,
      quadraticOpIterate H j b 0 = ((2 * (Real.pi : ℂ)) ^ d)⁻¹ *
        ∫ ξ : E d, (↑(-(∑ r, ∑ s, H⁻¹ r s * ξ r * ξ s)) : ℂ) ^ j * fourier b ξ

end JointExpansions.AN15.FourierMoments.Expected
