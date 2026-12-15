import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticEnergy

namespace OrdinaryV89.SexticLowerEnergy.Spec

open LocalUniformity.Eisenstein
open LocalUniformity.Eisenstein.CompletedSpec

/-- The two lower bounds for the normalized energy in Appendix B, (cut-big).
The character, twist, derivative bounds and radial majorant are fixed before
the moving weight and scale are chosen. -/
def lowerEnergyStatement : Prop :=
  ∀ {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) (v : ℝ)
    (B : ℕ → ℝ) (Φ : ℝ → ℝ) (f : SchwartzMap ℂ ℂ) (CΦ : ℝ),
    SexticIdeals.Spec.majorantValue Φ f CΦ →
    ∃ K : ℝ, 0 < K ∧ ∃ N₀ : ℕ,
      ∀ (N : ℕ), N₀ ≤ N →
      ∀ (W : SexticEnergy.Spec.weightValue) (D : PositiveScale),
        SexticEnergy.Spec.weightBoundsValue B W →
        Real.exp ((N : ℝ) / 5) ≤ D.val →
        D.val ≤ Real.exp (6 * N) →
        D.val * Real.exp (-(5 / 1000000 : ℝ) * N) ≤
          ‖SexticEnergy.Spec.idealSumValue ψ v W D 1‖ →
        let M := SexticEnergy.Spec.energyValue ψ v W Φ D
        K * (D.val ^ (1 / 6 : ℝ) / Real.log D.val) *
            Real.exp (-(1 / 100000 : ℝ) * N) ≤ M / D.val ^ 2 ∧
          D.val ^ (1 / 6 - 1 / 10000 : ℝ) < M / D.val ^ 2

end OrdinaryV89.SexticLowerEnergy.Spec
