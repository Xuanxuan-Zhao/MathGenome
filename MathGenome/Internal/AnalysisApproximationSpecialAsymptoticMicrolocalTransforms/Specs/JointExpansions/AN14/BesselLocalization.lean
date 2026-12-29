import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.CylinderLaurent
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.BesselCircle

open Filter Set Complex
open scoped Topology ContDiff Real ComplexConjugate
noncomputable section
namespace Specs.JointExpansions.AN14
open AN15 Division Transfer

def integerCircleType : Prop :=
  ∀ (n : ℕ) (w : ℂ), besselJ n w = (2 * (π : ℂ))⁻¹ *
    ∫ x : ℝ in -π..π, exp (I * (n * (x : ℂ) - w * Real.sin x))

/-- The ratio is 1+s. The inverse g returns s, so the inverse ratio is 1+g. -/
def besselLocalizationType : Prop :=
  ∃ (A ζ g : ℂ → ℂ) (t X : Hol) (χ : ℝ → ℂ) (R η r Z δ : ℝ),
    normalizedFoldChart besselPhase (besselScale : ℂ)⁻¹ A ζ t X ∧
    (∀ᶠ s in 𝓝 0, A s = 0) ∧
    HasDerivAt ζ (besselScale : ℂ) 0 ∧
    (∀ᶠ s in 𝓝 0, conj s = s → conj (ζ s) = ζ s) ∧
    (∀ᶠ p : ℂ × ℂ in 𝓝 (0,0), t (-p.1,p.2) = -t p ∧ X (-p.1,p.2) = -X p) ∧
    (∀ᶠ p : ℂ × ℂ in 𝓝 (0,0), conj p.1 = p.1 → conj p.2 = p.2 →
      conj (X p) = X p ∧ conj (inverseJacobian X p) = inverseJacobian X p ∧
        0 < (inverseJacobian X p).re) ∧
    inverseJacobian X (0,0) = besselScale ∧
    (∀ᶠ s in 𝓝 0, g (ζ s) = s) ∧
    (∀ v : ℂ, ‖v‖ < η → AnalyticAt ℂ g v ∧ ζ (g v) = v) ∧
    0 < r ∧ r < R ∧ 0 < Z ∧ Z < η ∧ η < r^2 ∧ 0 < δ ∧
    ContDiff ℝ ∞ χ ∧ tsupport χ ⊆ Ioo (-R) R ∧ (∀ u, |u| ≤ r → χ u = 1) ∧
    (∀ s : ℝ, |s| ≤ δ → ζ s = ((ζ s).re : ℂ) ∧ |(ζ s).re| ≤ Z ∧ g (ζ s) = s) ∧
    let a : Hol := fun p => inverseJacobian X (p.1,g p.2)
    let b : Hol := fun p => -I * sin (X (p.1,g p.2)) * a p
    AnalyticOnNhd ℂ a (domain R η) ∧ AnalyticOnNhd ℂ b (domain R η) ∧
    (∀ p ∈ domain R η, a (-p.1,p.2) = a p ∧ b (-p.1,p.2) = -b p) ∧
    ∀ M : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (s : ℝ), 0 < n → |s| ≤ δ →
      ‖besselJ n (n * (1 + (s : ℂ))) -
        (2 * (π : ℂ))⁻¹ * (∫ u : ℝ, wave (ζ s).re n u * (χ u * a (u,ζ s)))‖ ≤
          C / (n : ℝ)^M ∧
      ‖(2 * (π : ℂ))⁻¹ * (∫ x : ℝ in -π..π,
        exp (I * (n * (x : ℂ) - n * (1 + (s : ℂ)) * Real.sin x)) * (-I * Real.sin x)) -
        (2 * (π : ℂ))⁻¹ * (∫ u : ℝ, wave (ζ s).re n u * (χ u * b (u,ζ s)))‖ ≤
          C / (n : ℝ)^M
end Specs.JointExpansions.AN14
