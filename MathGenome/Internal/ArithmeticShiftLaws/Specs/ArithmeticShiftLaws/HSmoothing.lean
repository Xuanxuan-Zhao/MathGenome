import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.HKernel
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.HLaplace

open MeasureTheory Set Filter
open scoped Topology

namespace ArithmeticShiftLaws.HSmoothing.Spec

def SmoothingIdentity : Prop :=
  ∀ {Q : ℕ} [NeZero Q] (b : ZMod Q), IsUnit b →
    ∀ (K : ℝ → ℝ) (k : ℝ → ℂ), IsSmoothingKernel K →
    Continuous k → HasCompactSupport k →
    (∀ v : ℝ, (K v : ℂ) = ∫ u : ℝ, k u * Complex.exp (Complex.I * (u : ℂ) * v)) →
    ∀ T : ℝ,
      ((∫ t in Ici (0 : ℝ), HLaplace.Spec.centeredPsi b t * K (t - T)) : ℂ) =
        ∫ u : ℝ, k u * HLaplace.Spec.laplaceExtension b (-(u : ℂ) * Complex.I) *
          Complex.exp (-(u : ℂ) * Complex.I * (T : ℂ))

def CenteredSmoothingLimit : Prop :=
  ∀ {Q : ℕ} [NeZero Q] (b : ZMod Q), IsUnit b →
    ∀ (K : ℝ → ℝ), IsSmoothingKernel K →
    Tendsto (fun T : ℝ ↦ ∫ t in Ici (0 : ℝ),
      HLaplace.Spec.centeredPsi b t * K (t - T)) atTop (𝓝 0)

def SmoothingLimit : Prop :=
  ∀ {Q : ℕ} [NeZero Q] (b : ZMod Q), IsUnit b →
    ∀ (K : ℝ → ℝ), IsSmoothingKernel K →
    Tendsto (fun T : ℝ ↦ ∫ v : ℝ, HLaplace.Spec.normalizedPsi b (T + v) * K v)
      atTop (𝓝 (HProgression.Spec.progressionConstant Q))

end ArithmeticShiftLaws.HSmoothing.Spec
