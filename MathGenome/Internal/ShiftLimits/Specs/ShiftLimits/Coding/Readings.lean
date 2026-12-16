import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineReadingField
import Mathlib.MeasureTheory.Integral.Bochner.Basic

open MeasureTheory
open OrdinaryV89
open AffineRecords AffineModelSpec AffineFieldsSpec CodingModelSpec

namespace ShiftLimits.Coding.ReadingsSpec

/-- Finite readings with nonzero intercepts (§25, Lemma 25.3). -/
def finiteReadingsStatement : Prop :=
  ∀ {k : ℕ} {v : Factors k} (A : Model v) (V : PositiveRecord k → ℝ)
    (B : Cutoff) (ε : ℝ),
    Measurable[testField A] V → (∀ y, |V y| ≤ 1) → 0 < ε →
    ∃ (q₀ : ℕ+) (r : ℕ) (a : Fin r → ℕ+) (b : Fin r → ℤ)
      (W : Fin r → PositiveRecord k → ℂ)
      (F : ℝ × Phases k × ZMod q₀.val × (Fin r → ℂ) → ℝ),
      (∀ i, b i ≠ 0 ∧ Measurable[dilationInvariant A] (W i) ∧ (Set.range (W i)).Finite) ∧
      Measurable F ∧
      let f := fun y : PositiveRecord k =>
        F (A.prefixModel.u y, y.val.2.2.1, ProfiniteInt.residue q₀.val (A.prefixModel.z y),
          fun i => W i (shiftAt A (b i) (A.prefixModel.D (a i) y)))
      Measurable[completedSpace A] f ∧
      (∀ y, |f y| ≤ 1) ∧
      (∫ y, |V y - f y| ^ 2 ∂A.prefixModel.M B) < ε

end ShiftLimits.Coding.ReadingsSpec
