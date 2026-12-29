import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.Quadrature
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.SobolevPrimitives

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace JointExpansions.AN13.Sobolev
open Quadrature Quadrature.Spec

def errorKernel {m : ℕ} (μ : Measure ℝ) [IsFiniteMeasure μ] (q : Rule m)
    (r : ℕ) (t : ℝ) : ℝ :=
  Spec.integral μ (fun x => kernel r x t) - evaluate q (fun x => kernel r x t)

def kernelSpec : Prop :=
  ∀ {m : ℕ} {μ : Measure ℝ} [IsFiniteMeasure μ] {q : Rule m} {a b : ℝ},
    onInterval μ q a b → ∀ {r : ℕ}, 1 ≤ r →
    Measurable (errorKernel μ q r) ∧
    (∃ C : ℝ, ∀ t ∈ Icc a b, |errorKernel μ q r t| ≤ C) ∧
    (2 ≤ r → Continuous (errorKernel μ q r)) ∧
    (r = 1 → ∀ t, errorKernel μ q r t =
      Spec.integral μ ((Ioc t b).indicator (fun _ => 1)) -
      evaluate q ((Ioc t b).indicator (fun _ => 1)))

def representationSpec : Prop :=
  ∀ {m : ℕ} {μ : Measure ℝ} [IsFiniteMeasure μ] {q : Rule m} {a b : ℝ},
    onInterval μ q a b → ∀ {n : ℕ}, exactOn μ q (polynomials n) →
    ∀ {p : ℝ≥0∞}, 1 ≤ p → ∀ {f g : ℝ → ℝ},
    MemLp g p (volume.restrict (Icc a b)) → Regular a b n f g →
    Spec.integral μ f - evaluate q f = ∫ t in Icc a b, errorKernel μ q (n+1) t * g t

end JointExpansions.AN13.Sobolev
