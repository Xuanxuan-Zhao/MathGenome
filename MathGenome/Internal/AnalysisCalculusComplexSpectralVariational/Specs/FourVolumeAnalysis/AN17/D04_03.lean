import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.D04_01
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Basic.Real.Sign

namespace FourVolumeAnalysis.AN17

def Specs.soft_thresholding : Prop :=
  ∀ τ μ : ℝ, 0 < τ → 0 < μ →
    let f : ℝ → WithTop ℝ := fun x => ↑(τ * |x|)
    let e := realMoreauEnvelope f μ
    let b := μ * τ
    (∀ x a : ℝ, InnerProductSpace.toDual ℝ ℝ a ∈ subdifferential f x ↔
      if 0 < x then a = τ else if x < 0 then a = -τ else a ∈ Set.Icc (-τ) τ) ∧
    (∀ x : ℝ, proximalMap f μ x = Real.sign x * max (|x| - b) 0) ∧
    (∀ x : ℝ, moreauEnvelope f μ x = (e x : EReal) ∧
      e x = if |x| ≤ b then x^2 / (2 * μ) else τ * |x| - μ * τ^2 / 2) ∧
    (∀ x : ℝ, HasDerivAt e (if |x| ≤ b then x / μ else τ * Real.sign x) x) ∧
    (∀ x y : ℝ, |deriv e x - deriv e y| ≤ |x - y| / μ) ∧
    HasDerivWithinAt (deriv e) 0 (Set.Iic (-b)) (-b) ∧
    HasDerivWithinAt (deriv e) (1 / μ) (Set.Icc (-b) b) (-b) ∧
    HasDerivWithinAt (deriv e) (1 / μ) (Set.Icc (-b) b) b ∧
    HasDerivWithinAt (deriv e) 0 (Set.Ici b) b ∧
    ¬ DifferentiableAt ℝ (deriv e) (-b) ∧ ¬ DifferentiableAt ℝ (deriv e) b

end FourVolumeAnalysis.AN17
