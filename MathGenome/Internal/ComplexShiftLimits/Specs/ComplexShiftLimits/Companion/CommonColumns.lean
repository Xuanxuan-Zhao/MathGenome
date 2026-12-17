import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.BoxCoefficients
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZSeparate

noncomputable section

open Set LocalUniformity.Eisenstein LocalUniformity.Eisenstein.SeparationSpec
open scoped ContDiff

namespace Specs.ComplexShiftLimits.Companion.CommonColumns

open BoxCoefficients

/-- The compact support interval and its common open enlargement. -/
def window (a b c d : ℝ) (hac : a < c) (hdb : d < b) : Window ℝ where
  core := Icc c d
  outer := Ioo a b
  compact_core := isCompact_Icc
  open_outer := isOpen_Ioo
  core_subset := Icc_subset_Ioo hac hdb

/-- The Fourier monomial on the expansion interval, in turns from its left endpoint. -/
def mode (a b : ℝ) (r : ℤ) (x : ℝ) : ℂ :=
  fourier r (((x - a) / (b - a) : ℝ) : UnitAddCircle)

def growth (j : ℕ) (r : ℤ) : ℝ := (1 + |(r : ℝ)|) ^ j

/-- The common cutoff and all its modes work for every kernel with the given support. -/
def commonTests : Prop :=
  ∀ (a b c d : ℝ), a < c → c ≤ d → d < b → ∀ j : ℕ,
    ∃ (χ : ℝ → ℂ) (D : ℝ), 0 < D ∧ ContDiff ℝ ∞ χ ∧ tsupport χ ⊆ Ioo a b ∧
      (∀ x ∈ Icc c d, χ x = 1) ∧
      (∀ r : ℤ, let test := fun x => χ x * mode a b r x
        ContDiff ℝ ∞ test ∧ tsupport test ⊆ Ioo a b ∧
          HasCjBound j univ test (D * growth j r)) ∧
      ∀ (K : Kernel) (B : ℝ), 0 ≤ B →
        ContDiff ℝ (↑(2 * j + 4 : ℕ)) K →
        Function.support K ⊆ Icc c d ×ˢ Icc c d →
        derivativeBound a b B j K → ∀ x y : ℝ,
          let term := fun n : Fin 2 → ℤ =>
            coefficientValue a b K n *
              ((χ x * mode a b (n 0) x) * (χ y * mode a b (n 1) y))
          Summable (fun n => ‖term n‖) ∧ HasSum term (K (x, y))

/-- Arbitrary fixed finite column sets and row coefficients, with the unit test norm
measured by the NT-LU convention. The kernel support allows arbitrary sampling points. -/
def bilinear : Prop :=
  ∀ (a b c d : ℝ) (hac : a < c), c ≤ d → ∀ (hdb : d < b) (j : ℕ),
    ∃ C : ℝ, 0 < C ∧
      ∀ {ι β γ : Type} (rows : Finset ι) (cols₁ : Finset β) (cols₂ : Finset γ)
        (A : ι → β → ℂ) (E : ι → γ → ℂ) (x : β → ℝ) (y : γ → ℝ)
        (K : ι → Kernel) (B L R : ℝ), 0 ≤ B →
        (∀ h ∈ rows, ContDiff ℝ (↑(2 * j + 4 : ℕ)) (K h) ∧
          Function.support (K h) ⊆ Icc c d ×ˢ Icc c d ∧ derivativeBound a b B j (K h)) →
        SmoothRows (window a b c d hac hdb) j rows cols₁ A x L →
        SmoothRows (window a b c d hac hdb) j rows cols₂ E y R →
        (∑ h ∈ rows, ‖∑ i ∈ cols₁, ∑ k ∈ cols₂, A h i * E h k * K h (x i, y k)‖)
          ≤ C * B * L * R

end Specs.ComplexShiftLimits.Companion.CommonColumns
