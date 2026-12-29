import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Spatial
import MathGenome.Internal.LinearPDE.P201.Potential.NewtonPotential

noncomputable section
open MeasureTheory P201
open scoped ContDiff
namespace FourVolumes.EQ01.C04_03.Spec

def radialFlux : Prop :=
  ∀ {𝕜 : Type} [RCLike 𝕜] (n : ℕ), 1 ≤ n → ∀ r : ℝ, 0 < r →
    ∀ (g : ℝ → 𝕜) (d : 𝕜), HasDerivAt g d r →
    let u := fun x : Space n => g ‖x‖
    let normal := fun x : Space n => fderiv ℝ u x (r⁻¹ • x)
    let μ := sphereSurface (0 : Space n) r
    (∀ x : Space n, ‖x‖ = r → DifferentiableAt ℝ u x ∧ normal x = d) ∧
    Integrable normal μ ∧ (∫ x, normal x ∂μ) = (omega n * r ^ (n - 1)) • d

def kernelFlux : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ r : ℝ, 0 < r →
    let normal := fun x : Space n => fderiv ℝ (fundamentalKernel n) x (r⁻¹ • x)
    Integrable normal (sphereSurface (0 : Space n) r) ∧
    (∫ x, normal x ∂sphereSurface (0 : Space n) r) = -1

def fundamental : Prop :=
  ∀ {𝕜 : Type} [RCLike 𝕜] (n : ℕ), 1 ≤ n →
    let Φ := fun x : Space n => (fundamentalKernel n x : 𝕜)
    LocallyIntegrable Φ volume ∧
    ∀ φ : Test 𝕜 (⊤ : Domain n),
      (-distributionLaplacian (regularDistribution ⊤ Φ)) φ = φ 0

def newton : Prop :=
  ∀ {𝕜 : Type} [RCLike 𝕜] (n : ℕ), 1 ≤ n → ∀ f : Test 𝕜 (⊤ : Domain n),
    let Φ := fun x : Space n => (fundamentalKernel n x : 𝕜)
    let u := fun x : Space n => ∫ y, Φ y * f (x - y)
    (∀ x : Space n, Integrable (fun y => Φ y * f (x - y)) volume) ∧
    u = P102.U4.localConvolution (regularDistribution ⊤ Φ) f ∧
    P102.U4.rightCompactConvolution (regularDistribution ⊤ Φ) (regularDistribution ⊤ f)
      (P102.U4.regularDistribution_test_compactSupport f) = regularDistribution ⊤ u ∧
    ContDiff ℝ (⊤ : ℕ∞) u ∧ ∀ x, -laplacian u x = f x

end FourVolumes.EQ01.C04_03.Spec
