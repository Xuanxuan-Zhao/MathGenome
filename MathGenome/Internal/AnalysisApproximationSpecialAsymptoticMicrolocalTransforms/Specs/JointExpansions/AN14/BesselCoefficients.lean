import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.BesselLocalization

open Filter
open scoped Topology ComplexConjugate
noncomputable section
namespace Specs.JointExpansions.AN14
open AN15 Division Transfer

def coefficientDivision (R η : ℝ) (a : Hol) (f : ℕ → Hol)
    (α β : ℕ → ℂ → ℂ) (H : ℕ → Hol) : Prop :=
  f 0 = a ∧ ∀ j : ℕ, AnalyticOnNhd ℂ (f j) (domain R η) ∧
    step R η (f j) (α j) (β j) (H j) ∧
    ∀ p : ℂ × ℂ, f (j+1) p = deriv (fun u => H j (u,p.2)) p.1

def besselCoefficientsType : Prop :=
  ∀ (A ζ g : ℂ → ℂ) (t X : Hol) (R η : ℝ),
    normalizedFoldChart besselPhase (besselScale : ℂ)⁻¹ A ζ t X →
    (∀ᶠ s in 𝓝 0, A s = 0) →
    HasDerivAt ζ (besselScale : ℂ) 0 →
    (∀ᶠ s in 𝓝 0, conj s = s → conj (ζ s) = ζ s) →
    (∀ᶠ p : ℂ × ℂ in 𝓝 (0,0), t (-p.1,p.2) = -t p) →
    (∀ᶠ p : ℂ × ℂ in 𝓝 (0,0), conj p.1 = p.1 → conj p.2 = p.2 →
      conj (inverseJacobian X p) = inverseJacobian X p ∧ 0 < (inverseJacobian X p).re) →
    inverseJacobian X (0,0) = besselScale →
    (∀ᶠ s in 𝓝 0, g (ζ s) = s) →
    0 < R → 0 < η → η < R^2 →
    let a : Hol := fun p => inverseJacobian X (p.1,g p.2)
    AnalyticOnNhd ℂ a (domain R η) →
    (∀ p ∈ domain R η, a (-p.1,p.2) = a p) →
    (∃ f α β H, coefficientDivision R η a f α β H) ∧
    ∀ f α β H, coefficientDivision R η a f α β H →
      let v := fun z : ℝ => ζ ↑(z-1)
      let c := fun j z => (α j (v z)).re
      let d := fun j z => (β j (v z)).re
      c 0 1 = besselScale ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ z : ℝ, |z-1| < 2*δ →
        (∀ j, AnalyticAt ℝ (c j) z ∧ AnalyticAt ℝ (d j) z ∧
          α j (v z) = ↑(c j z) ∧ β j (v z) = ↑(d j z)) ∧
        d 0 z = 0 ∧ 0 < c 0 z ∧
        (z ≠ 1 → c 0 z ^ 4 = 4 * (v z).re / (z^2 - 1))
end Specs.JointExpansions.AN14
