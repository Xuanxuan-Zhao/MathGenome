import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.AffineFactors

open scoped BigOperators

namespace ComplexShiftLimits.AffineFormulaSpec

open ShiftSpec AffineDataSpec AffineFactorsSpec ResidueSpec

/-- Uniform factorization of the affine correlation for supplied models,
with the forms, period, height bound, and small-prime cutoff fixed. -/
def affineFormulaStatement : Prop :=
  ∀ {k K Y : ℕ} {q₀ : Positive} {C : ℝ} (forms : AffineForms k),
    AffineCutoffAdmissible forms q₀ K C Y →
    ∀ ε > (0 : ℝ), ∃ N₀ : ℕ, ∀ (N : Positive), N₀ ≤ N.val →
      ∀ (row : AffineRow k q₀) (χ : Fin k → ModelCharacter) (t : Fin k → ℝ),
        AffineModelsAdmissible row N K C χ t →
        ‖affineCorrelation forms row N -
          (∏ j, (twist (t j) ((forms.slope j).val * N.val) : ℂ)) *
          affineOscillatoryIntegral forms N K t *
          affineSmallPrimeMean forms row χ t Y *
          affineSingularProduct (affineUntwisted row χ t) Y *
          ∏ j, affineLargePrimeMean (affineUntwisted row χ t j) N Y‖ < ε

end ComplexShiftLimits.AffineFormulaSpec
