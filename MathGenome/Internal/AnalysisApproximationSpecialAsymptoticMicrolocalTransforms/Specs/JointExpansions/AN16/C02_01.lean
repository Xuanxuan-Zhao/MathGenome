import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.PointRecovery

noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace JointExpansions.AN16

def lineInverse (G : ℝ → ℂ) (u : ℝ) : ℂ :=
  (2 * (Real.pi : ℂ))⁻¹ * ∫ ξ : ℝ, Complex.exp (Complex.I * ↑(u * ξ)) * G ξ

def RecoversL1 (F : ℝ → ℝ → ℂ) (g : ℝ → ℂ) : Prop :=
  (∀ ε : ℝ, 0 < ε → Integrable (F ε)) ∧
  Tendsto (fun ε => ∫ u, ‖F ε u - g u‖) (𝓝[>] 0) (𝓝 0)

def Expected.fourierRecovery : Prop :=
  ∀ (g : ℝ → ℂ) (hg : Integrable g),
    RecoversL1 (abelInverse g hg) g ∧
    RecoversL1 (gaussianInverse g hg) g ∧
    (∀ u ℓ, HasLebesgueValue g u ℓ →
      Tendsto (fun ε => abelInverse g hg ε u) (𝓝[>] 0) (𝓝 ℓ) ∧
      Tendsto (fun ε => gaussianInverse g hg ε u) (𝓝[>] 0) (𝓝 ℓ)) ∧
    (Integrable (lineFourier g) →
      lineInverse (lineFourier g) =ᵐ[volume] g ∧
      ∀ u ℓ, HasLebesgueValue g u ℓ → lineInverse (lineFourier g) u = ℓ) ∧
    (lineFourier g =ᵐ[volume] 0 → g =ᵐ[volume] 0)

end JointExpansions.AN16
