import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open scoped BigOperators Pointwise

namespace LocalUniformity.InvPeriodsSpec

variable {M : ℕ} [NeZero M]

/-- Density with respect to normalized counting measure on the cyclic group. -/
noncomputable def density (A : Finset (ZMod M)) : ℝ := (A.card : ℝ) / M

noncomputable def exponent (α : ℝ) : ℕ := ⌈20 * Real.log (4 / α)⌉₊

noncomputable def sampleSize (C α : ℝ) : ℕ :=
  ⌈C * (exponent α : ℝ) * (exponent α : ℝ) ^ 2⌉₊

/-- The normalized counting (L^p) norm. -/
noncomputable def normP (p : ℕ) (f : ZMod M → ℝ) : ℝ :=
  (finiteAverage Finset.univ fun x => |f x| ^ p) ^ (1 / (p : ℝ))

/-- Average over the translates by elements of the given set. -/
noncomputable def averageTranslate (A : Finset (ZMod M)) (f : ZMod M → ℝ)
    (x : ZMod M) : ℝ := finiteAverage A fun a => f (x + a)

noncomputable def sumsetIndicator (A : Finset (ZMod M)) (x : ZMod M) : ℝ :=
  if x ∈ A + A then 1 else 0

noncomputable def profile (A : Finset (ZMod M)) : ZMod M → ℝ :=
  averageTranslate A (sumsetIndicator A)

/-- Convolution by the uniform probability density on T, with respect to
normalized counting measure. The density cancels the normalization. -/
noncomputable def smooth (T : Finset (ZMod M)) (f : ZMod M → ℝ) :
    ℕ → ZMod M → ℝ
  | 0 => f
  | n + 1 => fun x => finiteAverage T fun t => smooth T f n (x - t)

def almostPeriodsStatement : Prop :=
  ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ C : ℝ, C₀ ≤ C →
    ∀ (M : ℕ) [NeZero M] (A : Finset (ZMod M)), A.Nonempty →
    let α := density A
    let p := exponent α
    let m := sampleSize C α
    let g := profile A
    ∃ T : Finset (ZMod M), T.Nonempty ∧
      α ^ m * M / 2 ≤ (T.card : ℝ) ∧
      (∀ t ∈ T, normP p (fun x => g (x + t) - g x) ≤ 1 / (16 * (p : ℝ))) ∧
      let g₁ := smooth T g p
      normP p (fun x => g₁ x - g x) ≤ 1 / 16 ∧
        ∀ x, |averageTranslate A g₁ x - averageTranslate A g x| ≤
          α ^ (-(1 / (p : ℝ))) / 16 ∧
          α ^ (-(1 / (p : ℝ))) / 16 < 1 / 8

end LocalUniformity.InvPeriodsSpec
