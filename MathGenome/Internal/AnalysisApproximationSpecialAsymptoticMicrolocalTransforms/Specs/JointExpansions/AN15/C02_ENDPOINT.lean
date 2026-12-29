import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.EndpointChange
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.SectorData
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

open Set MeasureTheory Complex JointExpansions.AN15.SectorSpec
open scoped ContDiff
namespace Specs.JointExpansions.AN15

/-- The local endpoint at zero is immaterial for integration. The remaining
measurable set may in particular extend to infinity. -/
def endpoint : Prop :=
  ∀ (m : ℕ) (ν r : ℝ) (q : ℝ → ℝ) (A : ℝ → ℂ),
    0 < m → 0 < ν → 0 < r → 0 < q 0 →
    ContDiffOn ℝ ∞ q (Icc 0 r) → ContDiffOn ℝ ∞ A (Icc 0 r) →
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ r ∧ ∀ ε ∈ Ioc 0 δ,
    ∀ (s : Set ℝ) (φ : ℝ → ℝ) (a : ℝ → ℂ) (d σ : ℝ),
    MeasurableSet s → s ⊆ Ioi ε →
    AEMeasurable φ (volume.restrict s) → AEMeasurable a (volume.restrict s) →
    (∀ x ∈ Ioc 0 ε, φ x = φ 0 + x ^ m * q x ∧ a x = x ^ (ν - 1) • A x) →
    0 < d → (∀ x ∈ s, a x ≠ 0 → d ≤ φ x - φ 0) →
    IntegrableOn (fun x => Real.exp (-σ * (φ x - φ 0)) * ‖a x‖) s →
    ∃ c : ℕ → ℂ,
      c 0 = A 0 / ↑((m : ℝ) * q 0 ^ (ν / m)) * ↑(Real.Gamma (ν / m)) ∧
      ∀ θ : ℝ, 0 < θ → θ < Real.pi / 2 → ∀ N : ℕ, 1 ≤ N →
      ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ z : ℂ, |z.arg| ≤ θ → R < ‖z‖ →
        IntegrableOn (fun x => exp (-(z * φ x)) * a x) (Ioc 0 ε ∪ s) ∧
        ‖exp (z * φ 0) * (∫ x in Ioc 0 ε ∪ s, exp (-(z * φ x)) * a x) -
          ∑ j ∈ Finset.range N, c j * rightHalfPlanePower z (-↑((ν + j) / m : ℝ))‖ ≤
          C * ‖z‖ ^ (-((ν + N) / m))

end Specs.JointExpansions.AN15
