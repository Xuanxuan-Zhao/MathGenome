import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.CommonColumns

noncomputable section

open Set LocalUniformity.Eisenstein LocalUniformity.Eisenstein.SeparationSpec
open Specs.ComplexShiftLimits.Companion.BoxCoefficients
open Specs.ComplexShiftLimits.Companion.CommonColumns (window mode growth)
open scoped ContDiff BigOperators

namespace Specs.ArithmeticShiftLaws.GFourier

/-- The decay constant is uniform in the supported kernel and the derivative bound. -/
def CoefficientBound : Prop :=
  ∀ (a b : ℝ), a < b → ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧
    ∀ (K : Kernel) (B : ℝ), 0 ≤ B →
      ContDiffOn ℝ (↑(2 * j + 4 : ℕ)) K (Icc a b ×ˢ Icc a b) →
      interiorSupport a b K → derivativeBound a b B j K →
      ∀ n : Fin 2 → ℤ,
        ‖coefficientValue a b K n‖ ≤ C * B * weight j (n 0) * weight j (n 1)

/-- Absolute convergence in the uniform norm and recovery on the closed square. -/
def FourierExpansion : Prop :=
  ∀ (a b : ℝ), a < b → ∀ (j : ℕ) (K : Kernel) (B : ℝ), 0 ≤ B →
    ContDiffOn ℝ (↑(2 * j + 4 : ℕ)) K (Icc a b ×ˢ Icc a b) →
    interiorSupport a b K → derivativeBound a b B j K →
    ∃ F : C(Torus, ℂ), (⇑F = periodize a b K) ∧
      Summable (fun n => ‖coefficientValue a b K n • UnitAddTorus.mFourier n‖) ∧
      HasSum (fun n => coefficientValue a b K n • UnitAddTorus.mFourier n) F ∧
      ∀ z ∈ Icc a b ×ˢ Icc a b,
        F (fun i => (if i = 0 then (z.1 - a) / (b - a)
                     else (z.2 - a) / (b - a) : ℝ)) = K z

/-- The cutoff is chosen before the kernel and works for all its frequencies. -/
def CommonTests : Prop :=
  ∀ (a b c d : ℝ), a < c → c ≤ d → d < b → ∀ j : ℕ,
    ∃ (χ : ℝ → ℂ) (D : ℝ), 0 < D ∧ ContDiff ℝ ∞ χ ∧ tsupport χ ⊆ Ioo a b ∧
      (∀ x ∈ Icc c d, χ x = 1) ∧
      (∀ r : ℤ, let test := fun x => χ x * mode a b r x
        ContDiff ℝ ∞ test ∧ tsupport test ⊆ Ioo a b ∧
          HasCjBound j univ test (D * growth j r)) ∧
      ∀ (K : Kernel) (B : ℝ), 0 ≤ B →
        ContDiffOn ℝ (↑(2 * j + 4 : ℕ)) K (Icc a b ×ˢ Icc a b) →
        Function.support K ⊆ Icc c d ×ˢ Icc c d →
        derivativeBound a b B j K → ∀ x y : ℝ,
          let term := fun n : Fin 2 → ℤ =>
            coefficientValue a b K n *
              ((χ x * mode a b (n 0) x) * (χ y * mode a b (n 1) y))
          Summable (fun n => ‖term n‖) ∧ HasSum term (K (x, y))

/-- The coefficient decay absorbs the costs of both one-variable tests. -/
def WeightedDecaySummable : Prop :=
  ∀ j : ℕ, Summable (fun n : Fin 2 → ℤ =>
    (weight j (n 0) * growth j (n 0)) * (weight j (n 1) * growth j (n 1)))

/-- The two column systems have separate row norm bounds for common unit tests. -/
def BilinearBound : Prop :=
  ∀ (a b c d : ℝ) (hac : a < c), c ≤ d → ∀ (hdb : d < b) (j : ℕ),
    ∃ C : ℝ, 0 < C ∧
      ∀ {ι β γ : Type} (rows : Finset ι) (cols₁ : Finset β) (cols₂ : Finset γ)
        (A : ι → β → ℂ) (E : ι → γ → ℂ) (x : β → ℝ) (y : γ → ℝ)
        (K : ι → Kernel) (B L R : ℝ), 0 ≤ B →
        (∀ h ∈ rows, ContDiffOn ℝ (↑(2 * j + 4 : ℕ)) (K h) (Icc a b ×ˢ Icc a b) ∧
          Function.support (K h) ⊆ Icc c d ×ˢ Icc c d ∧ derivativeBound a b B j (K h)) →
        SmoothRows (window a b c d hac hdb) j rows cols₁ A x L →
        SmoothRows (window a b c d hac hdb) j rows cols₂ E y R →
        (∑ h ∈ rows, ‖∑ i ∈ cols₁, ∑ k ∈ cols₂, A h i * E h k * K h (x i, y k)‖)
          ≤ C * B * L * R

end Specs.ArithmeticShiftLaws.GFourier
