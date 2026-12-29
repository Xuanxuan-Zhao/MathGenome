import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.C01_03
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.C01_05
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.C02_02

open MeasureTheory Filter Set Topology
namespace JointExpansions.AN16.Expected

def ordinaryRecovery : Prop :=
  ∀ (f : ℝ → ℂ) (s₀ : ℂ), OrdinaryConvergent f s₀ →
    let A := laplacePartial f s₀
    (∃ B : ℝ, ∀ t : ℝ, 0 ≤ t → ‖A t‖ ≤ B) ∧
    (∀ w : ℂ, 0 < w.re → OrdinaryConvergent f (s₀ + w) ∧
      laplace A w = ordinaryLaplace f (s₀ + w) / w) ∧
    (∀ c : ℝ, 0 < c → LaplaceMem c 1 A ∧
      ∀ t : ℝ, 0 < t →
        Tendsto (fun ε => regularizedLine c (laplace A)
          (fun δ τ => Real.exp (-δ * |τ|)) ε t) (𝓝[>] 0) (𝓝 (A t))) ∧
    ∀ᵐ t ∂halfLine, DifferentiableAt ℝ A t ∧ f t = Complex.exp (s₀*t) * deriv A t

def ordinaryUniqueness : Prop :=
  ∀ (f g : ℝ → ℂ) (z : ℂ), ordinaryAbscissa f < z.re → ordinaryAbscissa g < z.re →
    (∃ᶠ s in 𝓝[≠] z, ordinaryLaplace f s = ordinaryLaplace g s) → f =ᵐ[halfLine] g

def mellinUniqueness : Prop :=
  ∀ (f g : ℝ → ℂ) (z : ℂ), z.re ∈ interior (mellinExponents f) →
    z.re ∈ interior (mellinExponents g) →
    (∃ᶠ s in 𝓝[≠] z, mellinTransform f s = mellinTransform g s) → f =ᵐ[logMeasure] g

end JointExpansions.AN16.Expected
