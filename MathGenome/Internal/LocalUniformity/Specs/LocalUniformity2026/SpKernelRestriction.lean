import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.SpKernelCharacter

open Filter

namespace LocalUniformity.SpKernelRestrictionSpec

open SpInvariantSpec SpInterpolateSpec SpGapsSpec SpKernelSpec SpKernelCharacterSpec

universe w u v

/-- Assembly on the filter where the horizontal character alternative holds.
The error, left factors and polynomial coefficients use structural budgets.
The retention constant may depend on the two character constants and the
upper bound for the selected dilation scale. -/
def kernelRestrictionStatement : Prop :=
  ∀ d k m : ℕ, ∃ C : ℕ → ℕ, (∀ j, 0 < C j) ∧
    ∀ K K₁ K₂ : ℝ, 1 ≤ K → 0 < K₁ → 0 < K₂ →
    ∃ ρ : ℝ, 0 < ρ ∧
    ∀ {ι : Type w} (l : Filter ι) (R : RootData.{w,u,v} ι) (A : DescentData R)
      (U : ι → ℝ) (D H p : ℕ) (b q : ℕ → ℕ),
      R.dimension = d → R.filtrationDegree = k →
      Monotone b → Monotone q →
      IsDescentState l R A → StateBounds l R A b m H →
      (∀ᶠ i in l,
        IsCharacterTestList D K (R.scale i) (R.primeScale i) (R.radius i) (R.positions i)
          (A.center i) (A.sign i) (U i) (A.retained i)) →
      ControlledWith l R q (L₁ A U) →
      (∀ᶠ i in l, ∃ e₀, KernelPayload A U i e₀ p K₁ K₂) →
      KernelOutcome l R A U (fun j => C j * (1 + b j + q j + p))
        (C 0 * (m + 1)) (C 0 * (1 + H)) ρ K₁ K₂

end LocalUniformity.SpKernelRestrictionSpec
