import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticEnergy

namespace OrdinaryV89.SexticUpperEnergy.Spec

open LocalUniformity.Eisenstein CompletedSpec

noncomputable section

/-- The upper bound for the energy in Appendix B, uniform over weights
with the prescribed common derivative bounds. -/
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

end

end OrdinaryV89.SexticUpperEnergy.Spec
