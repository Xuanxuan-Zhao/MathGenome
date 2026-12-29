import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.C04_01
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.ConicData
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.LocalMapping

noncomputable section
open TopologicalSpace MeasureTheory Filter Topology
open scoped ContDiff
namespace JointExpansions.AN19.DetectorConstruction
variable {n : ℕ} {U : Opens (E n)}

def Multiplier (γ : E n → ℂ) : Prop :=
  IsSymbol Set.univ 0 (fun z : E n × E n => γ z.2)

def Detects (q : E n × E n) (G : Set (E n × E n))
    (K : Kernel U) : Prop :=
  ∃ (χ χ₁ : TestSpace U) (γ : E n → ℂ) (Γ : Set (E n)),
    (∀ᶠ x in 𝓝 q.1, χ₁ x = 1) ∧
    (∀ x ∈ tsupport χ₁, ∀ᶠ y in 𝓝 x, χ y = 1) ∧
    Multiplier γ ∧ JointAnalysis.AN11.IsOpenCone Γ ∧ q.2 ∈ Γ ∧
    (∃ R : ℝ, 0 < R ∧ (∀ ξ ∈ Γ, R ≤ ‖ξ‖ → γ ξ = 1) ∧
      ∀ x ∈ tsupport χ₁, ∀ ξ, R ≤ ‖ξ‖ → γ ξ ≠ 0 → (x,ξ) ∈ G) ∧
    IsAmplitudeKernel (fun w => (χ₁ w.1 * χ w.2.1) * γ w.2.2) K ∧
    kernelSupport K ⊆ tsupport χ₁ ×ˢ tsupport χ ∧
    IsProperPsi 0 K ∧ KernelEllipticAt 0 K q ∧ kernelMicrosupport K ⊆ G ∧
    ∃ V a H, HasLocalLeftSymbol V 0 K a ∧ ConicNeighborhood V q H ∧
      ∃ R : ℝ, 0 < R ∧ ∀ z ∈ H, R ≤ ‖z.2‖ → a z = 1

def GlobalHs (s : ℝ) (v : DistributionSpace U) : Prop :=
  ∃ T : Tempered n, memSobolev s T ∧ ∃ θ : TestSpace U,
    (∀ x ∈ relativeSupport v, ∀ᶠ y in 𝓝 x, θ y = 1) ∧
    ∀ ψ : SchwartzTests n, T ψ =
      v (P102.U4.coefficientTestProduct ⟨ψ, ψ.smooth'.contDiffOn⟩ θ)

namespace Expected
def sobolev : Prop :=
  ∀ {n : ℕ} {U : Opens (E n)} (s : ℝ) (u : DistributionSpace U)
    (q : E n × E n) (G : Set (E n × E n)), ConicNeighborhood U q G →
    sobolevRegularAt s u q → ∃ K : Kernel U, Detects q G K ∧
      ∃ A, LocalMapping.DualAction K A ∧ GlobalHs s (A u)

def smooth : Prop :=
  ∀ {n : ℕ} {U : Opens (E n)} (u : DistributionSpace U)
    (q : E n × E n) (G : Set (E n × E n)), ConicNeighborhood U q G →
    smoothRegularAt u q → ∃ K : Kernel U, Detects q G K ∧
      ∃ A, LocalMapping.DualAction K A ∧ ∃ f : E n → ℂ,
        ContDiffOn ℝ ∞ f (U : Set _) ∧
        ∀ φ : TestSpace U, Integrable (fun x => f x * φ x) ∧ A u φ = testPairing f φ

/-- T is γ(D)(σu) on the ambient Euclidean space. Test the tail
against Schwartz functions, using the bilinear transpose convention. -/
def tail : Prop :=
  ∀ {n : ℕ} {U : Opens (E n)} (u : DistributionSpace U) (σ : TestSpace U)
    (σ₂ : TestSpace (⊤ : Opens (E n))) (γ : E n → ℂ),
    (∀ x ∈ tsupport σ, ∀ᶠ y in 𝓝 x, σ₂ y = 1) → Multiplier γ →
    ∃ T : Tempered n,
      (∀ φ : SchwartzTests n, Integrable (fun ξ => γ ξ * localizedFourier u σ ξ * φ ξ) ∧
        fourierDual T φ = testPairing (fun ξ => γ ξ * localizedFourier u σ ξ) φ) ∧
      ∃ f : SchwartzTests n, ∀ φ : SchwartzTests n, ∃ ψ : SchwartzTests n,
        (∀ x, ψ x = (1 - σ₂ x) * φ x) ∧ T ψ = testPairing f φ
end Expected
end JointExpansions.AN19.DetectorConstruction
