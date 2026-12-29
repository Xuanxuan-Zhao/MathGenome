import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.SobolevRepresentation
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.KernelSharpness

open MeasureTheory Set
open scoped ENNReal

namespace JointExpansions.AN13.Sobolev
open Quadrature Quadrature.Spec

/-- Theorem 10.3, with order r = n + 1. Membership in the set of
admissible constants gives the bound for every regular pair. -/
def sharpSobolevSpec : Prop :=
  ∀ {m : ℕ} {μ : Measure ℝ} [IsFiniteMeasure μ] {q : Rule m} {a b : ℝ},
    onInterval μ q a b → ∀ {n : ℕ}, exactOn μ q (polynomials n) →
    ∀ {p p' : ℝ≥0∞}, ENNReal.HolderConjugate p p' →
    let ν := volume.restrict (Icc a b)
    let K := errorKernel μ q (n + 1)
    (∀ f g : ℝ → ℝ, MemLp g p ν → Regular a b n f g →
      Spec.integral μ f - evaluate q f = ∫ t, K t * g t ∂ν) ∧
    IsLeast {C : ℝ | ∀ f g : ℝ → ℝ, MemLp g p ν → Regular a b n f g →
      |Spec.integral μ f - evaluate q f| ≤ C * lpNorm g p ν} (lpNorm K p' ν)

end JointExpansions.AN13.Sobolev
