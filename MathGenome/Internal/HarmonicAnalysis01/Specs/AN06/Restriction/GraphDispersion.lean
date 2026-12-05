import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Oscillation.CurvedPhaseData
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Interpolation.RieszThorin

open MeasureTheory
open scoped ENNReal ContDiff

namespace Specs.AN06.Restriction.GraphDispersion

open Specs.AN06.Fourier Specs.AN06.Oscillation
open ExpandedFA.Interpolation.RieszThorinSpec (SumSpace EndpointBound)

noncomputable section

def graphOutputExponentType : Type := ℕ → ℝ≥0∞
def graphOutputExponent : graphOutputExponentType :=
  fun d => ENNReal.ofReal (2 * ((d : ℝ) + 2) / d)

def graphInputExponentType : Type := ℕ → ℝ≥0∞
def graphInputExponent : graphInputExponentType :=
  fun d => ENNReal.ofReal (2 * ((d : ℝ) + 2) / ((d : ℝ) + 4))

def graphKernelType : Type := ∀ {d : ℕ}, Set (Euclidean d) →
  (Euclidean d → ℝ) → (Euclidean d → ℂ) → ℝ → Euclidean d → ℂ

def graphKernel : graphKernelType := fun U φ χ t =>
  integralFourierInv (graphSymbol U φ χ t)

def graphConvolutionType : Type := ∀ {d : ℕ}, Set (Euclidean d) →
  (Euclidean d → ℝ) → (Euclidean d → ℂ) → ℝ →
    (Euclidean d → ℂ) → Euclidean d → ℂ

def graphConvolution : graphConvolutionType := fun U φ χ t f x =>
  ∫ y, f y * graphKernel U φ χ t (x - y)

def exponentIdentitiesType : Prop :=
  ∀ {d : ℕ}, 0 < d →
    (graphInputExponent d)⁻¹ + (graphOutputExponent d)⁻¹ = 1 ∧
    (d : ℝ) * (1 / 2 - 1 / (graphOutputExponent d).toReal) =
      2 / (graphOutputExponent d).toReal

def kernelDecayType : Prop :=
  ∀ {d : ℕ} {U : Set (Euclidean d)} {φ : Euclidean d → ℝ} {χ : Euclidean d → ℂ},
    CurvedPhase U φ → SmoothCompactAmplitude U χ →
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, t ≠ 0 → ∀ x,
      ‖graphKernel U φ χ t x‖ ≤ C * |t| ^ (-(d : ℝ) / 2)

def convolutionFourierType : Prop :=
  ∀ {d : ℕ} {U : Set (Euclidean d)} {φ : Euclidean d → ℝ} {χ : Euclidean d → ℂ},
    IsOpen U → ContDiffOn ℝ ∞ φ U → SmoothCompactAmplitude U χ →
    ∀ (t : ℝ) (f : Euclidean d → ℂ), Integrable f →
      graphConvolution U φ χ t f =
        integralFourierInv (fun ξ => graphSymbol U φ χ t ξ * integralFourier f ξ)

def uniformL2Type : Prop :=
  ∀ {d : ℕ} {U : Set (Euclidean d)} {φ : Euclidean d → ℝ} {χ : Euclidean d → ℂ}
    (hU : IsOpen U) (hφ : ContinuousOn φ U) (hχ : SmoothCompactAmplitude U χ),
    ∃ B : ℝ, 0 < B ∧ ∀ (t : ℝ) (f : L2 d),
      ‖spatialMultiplier hU hφ hχ t f‖ ≤ B * ‖f‖

/-- The same operator on the sum restricts to convolution on L¹ and to the
Plancherel multiplier on L², so the actions agree on their intersection
and in particular on Schwartz inputs. -/
def dispersionType : Prop :=
  ∀ {d : ℕ} {U : Set (Euclidean d)} {φ : Euclidean d → ℝ} {χ : Euclidean d → ℂ}
    (h : CurvedPhase U φ) (hχ : SmoothCompactAmplitude U χ),
    let μ : Measure (Euclidean d) := volume
    ∃ A B C : ℝ, 0 < A ∧ 0 < B ∧ 0 < C ∧
      ∀ t : ℝ, t ≠ 0 →
        ∃ T : SumSpace μ 1 2 →ₗ[ℂ] (Euclidean d →ₘ[μ] ℂ),
          (∀ f : Lp ℂ 1 μ, ∃ hf : (f : Euclidean d →ₘ[μ] ℂ) ∈ SumSpace μ 1 2,
            (T ⟨f, hf⟩ : Euclidean d → ℂ) =ᵐ[μ] graphConvolution U φ χ t f) ∧
          (∀ f : L2 d, ∃ hf : (f : Euclidean d →ₘ[μ] ℂ) ∈ SumSpace μ 1 2,
            T ⟨f, hf⟩ = (spatialMultiplier h.2.1 h.2.2.2.1.continuousOn hχ t f :
              Euclidean d →ₘ[μ] ℂ)) ∧
          EndpointBound T 1 ∞ (A * |t| ^ (-(d : ℝ) / 2)) ∧
          EndpointBound T 2 2 B ∧
          ∀ f : Lp ℂ (graphInputExponent d) μ,
            ∃ hf : (f : Euclidean d →ₘ[μ] ℂ) ∈ SumSpace μ 1 2,
              MemLp (T ⟨f, hf⟩) (graphOutputExponent d) μ ∧
              (eLpNorm (T ⟨f, hf⟩) (graphOutputExponent d) μ).toReal ≤
                C * |t| ^ (-(2 / (graphOutputExponent d).toReal)) * ‖f‖

end

end Specs.AN06.Restriction.GraphDispersion
