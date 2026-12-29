import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.C04_01
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.CompactTransform

open MeasureTheory
namespace JointExpansions.AN19.ConeConvolution.Expected

def cutoff : Prop :=
  ∀ {n : ℕ} (v : DistributionSpace (n := n) ⊤) (h : IsCompact (relativeSupport v))
    (ψ : TestSpace (n := n) ⊤) (ξ : E n),
    Integrable (fun η => fourier ψ (ξ - η) * compactFourier v h η) ∧
    localizedFourier v ψ ξ = ((2 * (Real.pi : ℂ)) ^ n)⁻¹ *
      ∫ η, fourier ψ (ξ - η) * compactFourier v h η

def outside : Prop :=
  ∀ {n : ℕ} (v : DistributionSpace (n := n) ⊤) (h : IsCompact (relativeSupport v))
    (ψ : TestSpace (n := n) ⊤) (Γ Δ : Set (E n)), JointAnalysis.AN11.IsOpenCone Γ →
    (∀ ξ ∈ Δ, ∀ t : ℝ, 0 < t → t • ξ ∈ Δ) →
    closure (Δ ∩ Metric.sphere 0 1) ⊆ Γ →
    rapidOn (fun ξ => ∫ η in Γᶜ, fourier ψ (ξ - η) * compactFourier v h η) Δ

end JointExpansions.AN19.ConeConvolution.Expected
