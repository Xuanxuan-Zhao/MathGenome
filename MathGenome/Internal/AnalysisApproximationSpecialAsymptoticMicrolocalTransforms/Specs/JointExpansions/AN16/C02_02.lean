import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.LocalWeights
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.C02_01
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.VerticalIntegral

noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace JointExpansions.AN16

def onLine (c : ℝ) (F : ℂ → ℂ) (τ : ℝ) := F (c + Complex.I * τ)

def regularizedLine (c : ℝ) (F : ℂ → ℂ) (m : ℝ → ℝ → ℝ) (ε y : ℝ) : ℂ :=
  Real.exp (c*y) • ((2 * (Real.pi : ℂ))⁻¹ *
    ∫ τ : ℝ, Complex.exp (Complex.I * ↑(y * τ)) * (m ε τ : ℂ) * onLine c F τ)

def verticalValue (c : ℝ) (F : ℂ → ℂ) (y : ℝ) : ℂ :=
  Specs.JointExpansions.AN16.verticalIntegral c (fun s => Complex.exp (s*y) * F s)

/-- Use y=t for Laplace and y=-log x for Mellin. -/
def AbsoluteLineRecovery (c : ℝ) (f : ℝ → ℂ) (F : ℂ → ℂ) (y : ℝ → ℝ)
    (μ : Measure ℝ) (mem : (ℝ → ℂ) → Prop) (N : (ℝ → ℂ) → ENNReal) : Prop :=
  (∀ m : ℝ → ℝ → ℝ, (m = (fun ε τ => Real.exp (-ε * |τ|)) ∨
      m = (fun ε τ => Real.exp (-ε * τ^2))) →
    let J := fun ε x => regularizedLine c F m ε (y x)
    (∀ ε, 0 < ε → mem (J ε) ∧ ∀ x, 0 < x →
      Integrable (fun τ : ℝ => Complex.exp (Complex.I * ↑(y x * τ)) *
        (m ε τ : ℂ) * onLine c F τ)) ∧
    Tendsto (fun ε => N (J ε - f)) (𝓝[>] 0) (𝓝 0) ∧
    ∀ x ℓ, HasPositiveLebesgueValue f x ℓ →
      Tendsto (fun ε => J ε x) (𝓝[>] 0) (𝓝 ℓ)) ∧
  (Integrable (onLine c F) →
    (∀ x, 0 < x →
      Integrable (onLine c (fun s => Complex.exp (s * y x) * F s)) ∧
      verticalValue c F (y x) = Real.exp (c * y x) • lineInverse (onLine c F) (y x)) ∧
    (fun x => verticalValue c F (y x)) =ᵐ[μ] f ∧
    ∀ x ℓ, HasPositiveLebesgueValue f x ℓ → verticalValue c F (y x) = ℓ)

def Expected.absoluteLines : Prop :=
  ∀ (c : ℝ) (f : ℝ → ℂ),
    (LaplaceMem c 1 f →
      AbsoluteLineRecovery c f (laplace f) id halfLine (LaplaceMem c 1) (laplaceNorm c 1) ∧
      ∀ g, LaplaceMem c 1 g → onLine c (laplace f) = onLine c (laplace g) → f =ᵐ[halfLine] g) ∧
    (MellinMem c 1 f →
      AbsoluteLineRecovery c f (mellinTransform f) (fun x => -Real.log x)
        logMeasure (MellinMem c 1) (mellinNorm c 1) ∧
      ∀ g, MellinMem c 1 g → onLine c (mellinTransform f) = onLine c (mellinTransform g) →
        f =ᵐ[logMeasure] g)

end JointExpansions.AN16
