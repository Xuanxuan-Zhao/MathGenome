import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.GaussianKernel
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.D04_STABILITY
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.D04_SOBOLEV

open MeasureTheory Polynomial Set NumAnalysis206.Quadrature
open scoped ENNReal
namespace JointExpansions.AN13.Quadrature.Spec

/-- Corollary 10.6, including the normalized polynomial attaining the least constant. -/
def gaussianSobolev : Prop :=
  ∀ (μ : Measure ℝ) [IsFiniteMeasure μ] (n : ℕ), 1 ≤ n →
    FiniteMoment μ (2*n) → HasSupportPoints μ n →
    ∀ (a b : ℝ) (hab : a < b), μ.support ⊆ Icc a b →
    ∀ π : ℝ[X], IsMonicOrthogonal μ n π →
    ∀ x : Fin n → ℝ, Function.Injective x → (∀ i, π.IsRoot (x i)) →
    let q : Rule n := ⟨x, NumAnalysis206.Quadrature.Specs.gaussianWeightValue μ x⟩
    let V := {f : C(Icc a b, ℝ) | ∃ p : ℝ[X], p.natDegree ≤ 2*n-1 ∧
      ∀ y : Icc a b, f y = p.eval (y : ℝ)}
    let K := Sobolev.errorKernel μ q (2*n)
    let ν := volume.restrict (Icc a b)
    let A := (∫ y, (π.eval y)^2 ∂μ) / ((2*n).factorial : ℝ)
    let F := fun y : ℝ => (π.eval y)^2 / ((2*n).factorial : ℝ)
    (∀ f : C(Icc a b, ℝ),
      |integral μ (representative hab f) - evaluate q (representative hab f)| ≤
        2 * mass μ * Metric.infDist f V) ∧
    (∀ t ∈ Icc a b, 0 ≤ K t) ∧ (∫ t, K t ∂ν) = A ∧
    IsLeast {c : ℝ | ∀ f g : ℝ → ℝ, MemLp g ∞ ν → Sobolev.Regular a b (2*n-1) f g →
      |integral μ f - evaluate q f| ≤ c * lpNorm g ∞ ν} A ∧
    Sobolev.Regular a b (2*n-1) F (fun _ => 1) ∧
    MemLp (fun _ : ℝ => (1 : ℝ)) ∞ ν ∧ lpNorm (fun _ : ℝ => (1 : ℝ)) ∞ ν = 1 ∧
    |integral μ F - evaluate q F| = A

end JointExpansions.AN13.Quadrature.Spec
