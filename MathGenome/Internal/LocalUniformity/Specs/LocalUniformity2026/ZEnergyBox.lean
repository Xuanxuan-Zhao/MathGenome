import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

namespace LocalUniformity.Eisenstein.ZEnergy.BoxSpec

open MeasureTheory
open scoped ContDiff

/-- Coordinate box with a half-open interval in each coordinate. -/
def box {n : ℕ} (a b : Fin n → ℝ) : Set (Fin n → ℝ) :=
  Set.pi Set.univ (fun i => Set.Ioc (a i) (b i))

noncomputable def boxMean {n : ℕ} (a b : Fin n → ℝ) (f : (Fin n → ℝ) → ℂ) : ℂ :=
  (∏ i : Fin n, (b i - a i))⁻¹ • ∫ x in box a b, f x

noncomputable def boxPartial {n : ℕ} (f : (Fin n → ℝ) → ℂ)
    (i : Fin n) (x : Fin n → ℝ) : ℂ :=
  fderiv ℝ f x (Pi.single i 1)

def boxPoincareStatement : Prop :=
  ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ {a b : Fin n → ℝ} {δ : ℝ}, 0 < δ →
      (∀ i, a i < b i ∧ b i - a i ≤ δ) →
      ∀ {U : Set (Fin n → ℝ)}, IsOpen U → Set.Icc a b ⊆ U →
        ∀ {f : (Fin n → ℝ) → ℂ}, ContDiffOn ℝ ∞ f U →
          (∫ x in box a b, ‖f x - boxMean a b f‖ ^ 2) ≤
            C * δ ^ 2 * ∫ x in box a b, ∑ i : Fin n, ‖boxPartial f i x‖ ^ 2

end LocalUniformity.Eisenstein.ZEnergy.BoxSpec
