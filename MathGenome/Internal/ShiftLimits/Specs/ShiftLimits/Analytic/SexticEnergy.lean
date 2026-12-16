import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticEnergy

namespace ShiftLimits.Analytic.SexticEnergy.Spec

open LocalUniformity.Eisenstein.CompletedSpec
open OrdinaryV89

/-- The upper bound in Appendix B, using the Möbius sum and the weighted
second moment from the shared Eisenstein ideal definitions. -/
def upperBound : Prop :=
  ∀ {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q), ψ.IsPrimitive →
    ∀ (v : ℝ) (Φ : ℝ → ℝ) (radial : SchwartzMap ℂ ℂ) (CΦ : ℝ),
      SexticIdeals.Spec.majorantValue Φ radial CΦ →
      ∀ (B : ℕ → ℝ) (ε : ℝ), 0 < ε →
        ∃ C : ℝ, 0 < C ∧
          ∀ (W : SexticEnergy.Spec.weightValue) (D : PositiveScale),
            SexticEnergy.Spec.weightBoundsValue B W → 2 ≤ D.val →
            SexticEnergy.Spec.energyValue ψ v W Φ D ≤
              C * D.val ^ ε * (D.val ^ 2 + D.val ^ (2 + 1 / 6 - 1 / 300 : ℝ))

/-- Both bounds in (cut-big). The lower bound constant and the threshold for
(N) are uniform over weights with the prescribed derivative bounds. -/
def lowerBound : Prop :=
  ∀ {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q), ψ.IsPrimitive →
    ∀ (v : ℝ) (Φ : ℝ → ℝ) (radial : SchwartzMap ℂ ℂ) (CΦ : ℝ),
      SexticIdeals.Spec.majorantValue Φ radial CΦ →
      ∀ (B : ℕ → ℝ), ∃ K : ℝ, 0 < K ∧ ∃ N₀ : ℕ,
        ∀ (N : ℕ), N₀ ≤ N →
          ∀ (W : SexticEnergy.Spec.weightValue) (D : PositiveScale),
            SexticEnergy.Spec.weightBoundsValue B W →
            Real.exp ((N : ℝ) / 5) ≤ D.val → D.val ≤ Real.exp (6 * (N : ℝ)) →
            D.val * Real.exp (-(5 / 1000000 : ℝ) * (N : ℝ)) ≤
              ‖SexticEnergy.Spec.idealSumValue ψ v W D 1‖ →
            let M := SexticEnergy.Spec.energyValue ψ v W Φ D
            K * (D.val ^ (1 / 6 : ℝ) / Real.log D.val) *
                Real.exp (-(1 / 100000 : ℝ) * (N : ℝ)) ≤ M / D.val ^ 2 ∧
              D.val ^ (1 / 6 - 1 / 10000 : ℝ) < M / D.val ^ 2

end ShiftLimits.Analytic.SexticEnergy.Spec
