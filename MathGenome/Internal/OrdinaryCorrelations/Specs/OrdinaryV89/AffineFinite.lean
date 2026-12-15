import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineReadingField
import Mathlib.MeasureTheory.Integral.Bochner.Basic

open MeasureTheory

namespace OrdinaryV89.AffineFiniteSpec

open AffineRecords AffineModelSpec AffineFieldsSpec AffineReadingFieldSpec CodingModelSpec

/-- Finite readings with nonzero intercepts (Lemma 17.3). Each member of the
finite family carries the positive slope, signed nonzero intercept and
finite-valued dilation-invariant observable through `IsFiniteReading`. -/
def finiteReadingsStatement : Prop :=
  ∀ {k : ℕ} {v : Factors k} (A : Model v) (V : PositiveRecord k → ℝ)
    (B : Cutoff) (ε : ℝ),
    Measurable[testField A] V → (∀ y, |V y| ≤ 1) → 0 < ε →
    ∃ (q : ℕ+) (s : Finset {G // IsFiniteReading A G})
      (F : ℝ × Phases k × ZMod q.val × (s → ℂ) → ℝ),
      Measurable F ∧
      let f := fun y : PositiveRecord k =>
        F (A.prefixModel.u y, y.val.2.2.1,
          ProfiniteInt.residue q.val (A.prefixModel.z y), fun G : s => G.val.val y)
      (∀ y, |f y| ≤ 1) ∧
        (∫ y, |V y - f y| ^ 2 ∂A.prefixModel.M B) < ε

end OrdinaryV89.AffineFiniteSpec
