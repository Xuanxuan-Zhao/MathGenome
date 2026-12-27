import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.D03_01
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.MollifierTests
import MathGenome.Internal.FourierSobolev.Specs.P102.U4.PointSupport
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

noncomputable section
open P102.U4 TopologicalSpace Filter MeasureTheory
open scoped Topology
namespace JointAnalysis.AN11.Expected

def diracWavefront : Prop :=
  ∀ d : ℕ,
    let δ := pointMass ℂ (Ambient d) 0
    (∀ (χ : TestSpace ℂ (Ambient d)), (∀ᶠ x in 𝓝 0, χ x = 1) →
      ∀ ξ, localizedFourierValue δ χ ξ = 1) ∧
    wavefrontSetValue δ = {p | p.1 = 0 ∧ p.2 ≠ 0}

def diracConormal : Prop :=
  ∀ {m d : ℕ}, m < d → ∀ (i : Space m → Space d) (x : Space m), i x = 0 →
    ∃ η : Space d, (i x, η) ∈ wavefrontSetValue (pointMass ℂ (Ambient d) 0) ∧
      (fderiv ℝ i x).adjoint η = 0

def diracSquares : Prop :=
  ∀ {d : ℕ}, 0 < d → ∀ ρ : TestSpace ℝ (Ambient d), (∫ z, ρ z) = 1 →
    (∀ ε : ℝ, 0 < ε → ∀ x : Space d, ∃ ψ : TestSpace ℂ (Ambient d),
      (∀ y, ψ y = (scaledKernel (𝕜 := ℝ) ρ ε (x - y) : ℂ)) ∧
      pointMass ℂ (Ambient d) 0 ψ = (scaledKernel (𝕜 := ℝ) ρ ε x : ℂ)) ∧
    0 < (∫ z, ρ z ^ 2) ∧
    (∀ φ : TestSpace ℂ (Ambient d), (∀ᶠ x in 𝓝 0, φ x = 1) →
      (∀ᶠ ε : ℝ in 𝓝[>] 0, (∫ x, (scaledKernel (𝕜 := ℝ) ρ ε x : ℂ) ^ 2 * φ x) =
        (((ε ^ d)⁻¹ * ∫ z, ρ z ^ 2 : ℝ) : ℂ)) ∧
      Tendsto (fun ε => (∫ x, (scaledKernel (𝕜 := ℝ) ρ ε x : ℂ) ^ 2 * φ x).re)
        (𝓝[>] 0) atTop) ∧
    ¬ ∃ T : DistributionSpace ℂ (Ambient d), ∀ φ : TestSpace ℂ (Ambient d),
      Tendsto (fun ε => ∫ x, (scaledKernel (𝕜 := ℝ) ρ ε x : ℂ) ^ 2 * φ x) (𝓝[>] 0) (𝓝 (T φ))

end JointAnalysis.AN11.Expected
