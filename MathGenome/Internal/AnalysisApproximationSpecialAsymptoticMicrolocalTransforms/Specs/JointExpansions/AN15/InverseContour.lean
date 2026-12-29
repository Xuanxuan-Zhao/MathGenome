import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.GevreyData
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.ContourData
import Mathlib.Analysis.Calculus.FDeriv.Basic

noncomputable section
open Set
open scoped Real
namespace JointExpansions.AN15.InverseSpec
open Watson SectorSpec GevreySpec

def reciprocal (F : ℂ → ℂ) (w : ℂ) := F (1 / w) / w
def reciprocalType := (ℂ → ℂ) → ℂ → ℂ

def kernel (F : ℂ → ℂ) (s w : ℂ) := Complex.exp (s*w) * reciprocal F w
def kernelType := (ℂ → ℂ) → ℂ → ℂ → ℂ

def transform (F : ℂ → ℂ) (β L : ℝ) (s : ℂ) :=
  (2 * π * Complex.I : ℂ)⁻¹ * Watson.integral β L (kernel F s)
def transformType := (ℂ → ℂ) → ℝ → ℝ → ℂ → ℂ

def inverseContourType : Prop :=
  ∀ {η r₀ β : ℝ} {F : ℂ → ℂ} {a : ℕ → ℂ},
    0 < η → η < π / 2 → 0 < r₀ →
    (∀ z ∈ openSector (Iio r₀) 0 (angle η), DifferentiableAt ℂ F z) →
    (∀ δ : ℝ, 0 < δ → δ < angle η →
      UniformGevreyOne (closedSector (Iio r₀) 0 δ) F a) →
    0 < β → β < η →
    ∃ R : ℝ, 1 / r₀ < R ∧ ∀ L ≥ R, ∀ s ∈ openSector univ 0 β,
      Watson.HasIntegral β L (kernel F s) (Watson.integral β L (kernel F s)) ∧
      DifferentiableAt ℂ (transform F β L) s ∧
      ∀ M ≥ R, transform F β L s = transform F β M s
end JointExpansions.AN15.InverseSpec
