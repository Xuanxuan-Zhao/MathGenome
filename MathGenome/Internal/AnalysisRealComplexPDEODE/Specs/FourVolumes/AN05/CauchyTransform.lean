import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Distributions
import Mathlib.Analysis.Calculus.ContDiff.Convolution

noncomputable section
open MeasureTheory Set Complex
open scoped ContDiff Real
namespace FourVolumes.AN05

def cauchyKernel (w : ℂ) : ℂ := 1 / ((Real.pi : ℂ) * w)

def cauchyTransform (a : ℂ → ℂ) (z : ℂ) : ℂ :=
  (1 / (Real.pi : ℂ)) * ∫ w, a w / (z - w)

def planeDbar (a : ℂ → ℂ) (z : ℂ) : ℂ :=
  (fderiv ℝ a z 1 + I * fderiv ℝ a z I) / 2

namespace Expected
def cauchyKernelType := ℂ → ℂ
def cauchyTransformType := (ℂ → ℂ) → ℂ → ℂ

def kernelLocal : Prop := LocallyIntegrable cauchyKernel volume

def kernelDelta : Prop :=
  ∀ φ : ℂ → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    -(∫ w, cauchyKernel w * planeDbar φ w) = φ 0

def transformSolution : Prop :=
  ∀ a : ℂ → ℂ, ContDiff ℝ ∞ a → HasCompactSupport a →
    ContDiff ℝ ∞ (cauchyTransform a) ∧ planeDbar (cauchyTransform a) = a ∧
    cauchyTransform (planeDbar a) = a ∧
    ∀ z v : ℂ, fderiv ℝ (cauchyTransform a) z v =
      cauchyTransform (fun w => fderiv ℝ a w v) z

def transformParameters : Prop :=
  ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (s : Set P) (a : P → ℂ → ℂ), IsOpen s →
    ContDiffOn ℝ ∞ (Function.uncurry a) (s ×ˢ univ) →
    (∀ p ∈ s, ∃ U : Set P, IsOpen U ∧ p ∈ U ∧ U ⊆ s ∧
      ∃ K : Set ℂ, IsCompact K ∧ ∀ q w, q ∈ U → w ∉ K → a q w = 0) →
    let T := fun q : P × ℂ => cauchyTransform (a q.1) q.2
    ContDiffOn ℝ ∞ T (s ×ˢ univ) ∧
      ∀ q : P × ℂ, q.1 ∈ s → ∀ v : P × ℂ, fderiv ℝ T q v =
        cauchyTransform (fun w => fderiv ℝ (Function.uncurry a) (q.1,w) v) q.2
end Expected
end FourVolumes.AN05
