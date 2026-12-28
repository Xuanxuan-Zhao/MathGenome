import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.FreeTransport

noncomputable section
open MeasureTheory Filter ExpandedFA.Unbounded
open scoped Topology ContDiff
namespace FourVolumeAnalysis.AN09.TransportGaugeSpec
open FreeTransportSpec

def Q (v : ℝ → ℝ) (x : ℝ) := ∫ y in Set.Iic x, v y
def Qplus (v : ℝ → ℝ) := ∫ y, v y
def Qminus (_ : ℝ → ℝ) : ℝ := 0
def phase (v : ℝ → ℝ) (x : ℝ) := Complex.exp (Complex.I * Q v x)

def gauge : Prop := ∀ (v : ℝ → ℝ), ContDiff ℝ ∞ v → HasCompactSupport v →
  Tendsto (Q v) atTop (𝓝 (Qplus v)) ∧ Tendsto (Q v) atBot (𝓝 (Qminus v)) ∧
  (∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ in 𝓝[≠] 0, ∀ x : ℝ,
    ‖(t : ℂ)⁻¹ * (phase v (x-t) - phase v x) -
      (-Complex.I * v x * phase v x)‖ ≤ ε) ∧
  ∃ (M : Space ≃ₗᵢ[ℂ] Space) (V : Space →L[ℂ] Space) (A : operatorType),
    (∀ f, ⇑(M f) =ᵐ[volume] fun x => Complex.exp (-Complex.I * Q v x) * f x) ∧
    (∀ f, ⇑(M.symm f) =ᵐ[volume] fun x => phase v x * f x) ∧
    (∀ f, ⇑(V f) =ᵐ[volume] fun x => (v x : ℂ) * f x) ∧
    (∀ (h : selfAdjoint) (t : ℝ) (f : Space),
      ⇑(WaveSpec.waveEvolutionValue operatorValue h (-t) (M.symm f)) =ᵐ[volume]
        fun x => phase v (x-t) * f (x-t)) ∧
    (∀ (h : selfAdjoint) (f : Space),
      (∃ g, Tendsto (fun t : ℝ => (t : ℂ)⁻¹ •
        (WaveSpec.waveEvolutionValue operatorValue h (-t) (M.symm f) - M.symm f))
        (𝓝[≠] 0) (𝓝 g)) ↔ f ∈ operatorValue.domain) ∧
    (∀ f g : Space, (f,g) ∈ A.graph ↔ (M.symm f,M.symm g) ∈ operatorValue.graph) ∧
    (∀ f g : Space, (f,g) ∈ A.graph ↔ (f,g - V f) ∈ operatorValue.graph) ∧
    SymmetricSpec.selfAdjoint A ∧
    (∀ h, WaveSpec.acSpaceValue A h = ⊤) ∧
    ∀ h (h₀ : selfAdjoint) t f, WaveSpec.waveEvolutionValue A h t f =
      M (WaveSpec.waveEvolutionValue operatorValue h₀ t (M.symm f))

end FourVolumeAnalysis.AN09.TransportGaugeSpec
