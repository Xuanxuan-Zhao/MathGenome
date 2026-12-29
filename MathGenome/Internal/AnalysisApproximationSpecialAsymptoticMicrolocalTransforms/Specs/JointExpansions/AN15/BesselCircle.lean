import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.BesselChart
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.BesselSeries
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.RealTransfer

open Filter Asymptotics Set Complex
open scoped Topology ContDiff
noncomputable section
namespace Specs.JointExpansions.AN15
open Division Transfer

def circleLocalization : Prop :=
  ∃ (A ζ g : ℂ → ℂ) (t X a : Hol) (χ : ℝ → ℂ) (R η r Z δ : ℝ),
    normalizedFoldChart besselPhase (besselScale : ℂ)⁻¹ A ζ t X ∧
    (∀ᶠ s in 𝓝 0, A s = 0) ∧
    (∀ᶠ p : ℂ × ℂ in 𝓝 (0,0), t (-p.1,p.2) = -t p ∧ X (-p.1,p.2) = -X p) ∧
    (fun s => ζ s - (besselScale : ℂ) * s) =O[𝓝 (0 : ℂ)] (fun s => s^2) ∧
    AnalyticAt ℂ g 0 ∧ (∀ᶠ z in 𝓝 0, ζ (g z) = z) ∧
    0 < r ∧ r < R ∧ 0 < Z ∧ Z < η ∧ η < r^2 ∧ 0 < δ ∧
    ContDiff ℝ ∞ χ ∧ tsupport χ ⊆ Ioo (-R) R ∧ (∀ u, |u| ≤ r → χ u = 1) ∧
    a = (fun p => inverseJacobian X (p.1,g p.2)) ∧
    AnalyticOnNhd ℂ a (domain R η) ∧
    (∀ s : ℝ, |s| ≤ δ → ζ s = ((ζ s).re : ℂ) ∧ |(ζ s).re| ≤ Z ∧ g (ζ s) = s) ∧
    (∃ (α β : ℂ → ℂ) (H : Hol), step R η a α β H ∧
      α 0 = besselScale ∧ ∀ z, ‖z‖ < η → β z = 0) ∧
    ∀ M : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (s : ℝ), 0 < n → |s| ≤ δ →
      ‖JointExpansions.AN15.besselJ n (n * (1 + (s : ℂ))) -
        (2 * (Real.pi : ℂ))⁻¹ * (∫ u : ℝ, wave (ζ s).re n u * (χ u * a (u,ζ s)))‖ ≤
          C / (n : ℝ)^M
end Specs.JointExpansions.AN15
