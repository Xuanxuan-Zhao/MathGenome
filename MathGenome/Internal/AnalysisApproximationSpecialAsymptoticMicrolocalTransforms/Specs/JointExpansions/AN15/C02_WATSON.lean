import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.SectorData
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.C02_GAMMA_MOMENT
import Mathlib.MeasureTheory.Function.LocallyIntegrable

open MeasureTheory Set Complex JointExpansions.AN15.SectorSpec
namespace Specs.JointExpansions.AN15
universe u

def watsonTail : Prop :=
  ∀ (F : ℝ → ℂ) (η σ B θ : ℝ) (z : ℂ), 0 < η →
    IntegrableOn (fun t => Real.exp (-σ * t) * ‖F t‖) (Ioi η) →
    (∫ t in Ioi η, Real.exp (-σ * t) * ‖F t‖) ≤ B →
    ‖z‖ * Real.cos θ ≤ z.re → 2 * max σ 0 ≤ ‖z‖ * Real.cos θ →
    IntegrableOn (fun t : ℝ => ‖exp (-(z * t)) * F t‖) (Ioi η) ∧
    (∫ t : ℝ in Ioi η, ‖exp (-(z * t)) * F t‖) ≤
      B * Real.exp (-η * ‖z‖ * Real.cos θ / 2)

def WatsonLocal {P : Type u} (F : P → ℝ → ℂ) (c : ℕ → P → ℂ)
    (α δ η : ℝ) (N : ℕ) : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ p t, 0 < t → t ≤ η →
    ‖F p t - ∑ j ∈ Finset.range N, c j p * ↑(t ^ (α + j * δ - 1))‖ ≤
      A * t ^ (α + N * δ - 1)

def WatsonTailBound {P : Type u} (F : P → ℝ → ℂ) (η : ℝ) : Prop :=
  ∃ σ B : ℝ, ∀ p, IntegrableOn (fun t => Real.exp (-σ * t) * ‖F p t‖) (Ioi η) ∧
    (∫ t in Ioi η, Real.exp (-σ * t) * ‖F p t‖) ≤ B

def WatsonConclusion {P : Type u} (F : P → ℝ → ℂ) (c : ℕ → P → ℂ)
    (α δ θ : ℝ) (N : ℕ) : Prop :=
  (∃ R : ℝ, ∀ z : ℂ, |z.arg| ≤ θ → R < ‖z‖ → ∀ p,
    IntegrableOn (fun t : ℝ => exp (-(z * t)) * F p t) (Ioi 0)) ∧
  SectorBigOAtInfinity {z | |z.arg| ≤ θ}
    (fun z p => (∫ t : ℝ in Ioi 0, exp (-(z * t)) * F p t) -
      ∑ j ∈ Finset.range N, c j p * (↑(Real.Gamma (α + j * δ)) *
        rightHalfPlanePower z (-↑(α + j * δ : ℝ))))
    (fun r => r ^ (-(α + N * δ)))

def watsonFinite : Prop :=
  ∀ {P : Type u} (F : P → ℝ → ℂ) (c : ℕ → P → ℂ) (α δ η θ : ℝ) (N : ℕ),
    0 < α → 0 < δ → 0 < η → 0 < θ → θ < Real.pi / 2 →
    (∀ p, LocallyIntegrableOn (F p) (Ioi 0)) →
    (∀ j < N, ∃ D : ℝ, ∀ p, ‖c j p‖ ≤ D) →
    WatsonLocal F c α δ η N → WatsonTailBound F η →
    WatsonConclusion F c α δ θ N

def watson : Prop :=
  ∀ {P : Type u} (F : P → ℝ → ℂ) (c : ℕ → P → ℂ) (α δ η : ℝ),
    0 < α → 0 < δ → 0 < η →
    (∀ p, LocallyIntegrableOn (F p) (Ioi 0)) →
    (∀ j, ∃ D : ℝ, ∀ p, ‖c j p‖ ≤ D) →
    (∀ N ≥ 1, WatsonLocal F c α δ η N) → WatsonTailBound F η →
    ∀ θ : ℝ, 0 < θ → θ < Real.pi / 2 →
    ∀ N ≥ 1, WatsonConclusion F c α δ θ N

end Specs.JointExpansions.AN15
