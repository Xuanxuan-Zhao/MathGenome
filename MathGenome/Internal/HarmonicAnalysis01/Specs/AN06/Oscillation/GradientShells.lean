import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Oscillation.CurvedPhaseData

/-! The two nonstationary estimates used in the proof of AN-06, Lemma 5.4. -/

open MeasureTheory Set
open scoped ContDiff

namespace Specs.AN06.Oscillation

open Specs.AN06.Fourier

/-- Smooth cutoffs of the prescribed radii. The estimates apply without radial symmetry. -/
def IsGradientCutoff {d : ℕ} (ψ : Euclidean d → ℝ) : Prop :=
  ContDiff ℝ ∞ ψ ∧
    (∀ y, ‖y‖ ≤ 1 → ψ y = 1) ∧
    (∀ y, 2 ≤ ‖y‖ → ψ y = 0)

/-- Uniform bound on each difference of two successive gradient cutoffs. -/
def gradientShellEstimateType : Prop :=
  ∀ {d : ℕ} {U : Set (Euclidean d)} {φ : Euclidean d → ℝ}
    {a : Euclidean d → ℂ} {ψ : Euclidean d → ℝ},
    IsOpen U → ContDiffOn ℝ ∞ φ U → SmoothCompactAmplitude U a → IsGradientCutoff ψ →
    ∀ N : ℕ, 1 ≤ N → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (v : Euclidean d) (r lam : ℝ), 0 < r → r ≤ 1 → lam ≠ 0 →
        let β := translatedGradient U φ v
        let b := fun x => a x *
          ((ψ ((2 * r)⁻¹ • β x) - ψ (r⁻¹ • β x) : ℝ) : ℂ)
        ‖oscillatoryIntegral U φ b lam v‖ ≤
          C * |lam|⁻¹ ^ N * r⁻¹ ^ (2 * N) *
            (volume : Measure (Euclidean d)).real
              (tsupport a ∩ {x | r ≤ ‖β x‖ ∧ ‖β x‖ ≤ 4 * r})

/-- Uniform bound on the final piece at a scale between one half and one. -/
def gradientOuterEstimateType : Prop :=
  ∀ {d : ℕ} {U : Set (Euclidean d)} {φ : Euclidean d → ℝ}
    {a : Euclidean d → ℂ} {ψ : Euclidean d → ℝ},
    IsOpen U → ContDiffOn ℝ ∞ φ U → SmoothCompactAmplitude U a → IsGradientCutoff ψ →
    ∀ N : ℕ, 1 ≤ N → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (v : Euclidean d) (r lam : ℝ), 1 / 2 ≤ r → r ≤ 1 → lam ≠ 0 →
        let β := translatedGradient U φ v
        let b := fun x => a x * ((1 - ψ (r⁻¹ • β x) : ℝ) : ℂ)
        ‖oscillatoryIntegral U φ b lam v‖ ≤ C * |lam|⁻¹ ^ N

end Specs.AN06.Oscillation
