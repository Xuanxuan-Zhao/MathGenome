import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.DAffineData

namespace ArithmeticShiftLaws.D3FiniteReadingsSpec

open MeasureTheory
open OrdinaryV89 (ProfiniteInt)
open OrdinaryV89.AffineRecords (Factors)
open OrdinaryV89.CodingModelSpec (Cutoff)
open DAffineDataSpec (Model PositiveRecord Phases testField dilationInvariant
  completedSpace reference shiftAt)

/-- Lemma D.3. The decoder sees one finite residue of the input record.
The invariant readings can depend on the full records at their affine arguments. -/
def finiteReadingsStatement : Prop :=
  ∀ {k : ℕ} {v : Factors k} (A : Model v) (V : PositiveRecord k → ℝ)
    (B : Cutoff) (ε : ℝ),
    Measurable[testField A] V → (∀ᵐ y ∂reference A, |V y| ≤ 1) → 0 < ε →
    ∃ (q₀ : ℕ+) (r : ℕ) (a : Fin r → ℕ+) (b : Fin r → ℤ)
      (W : Fin r → PositiveRecord k → ℂ)
      (F : ℝ × Phases k × ZMod q₀.val × (Fin r → ℂ) → ℝ),
      (∀ i, b i ≠ 0 ∧ Measurable[dilationInvariant A] (W i) ∧
        (Set.range (W i)).Finite) ∧
      Measurable F ∧
      let f := fun y : PositiveRecord k =>
        F (A.prefixModel.u y, y.val.2.2.1, ProfiniteInt.residue q₀.val (A.prefixModel.z y),
          fun i => W i (shiftAt A (b i) (A.prefixModel.D (a i) y)))
      Measurable[completedSpace A] f ∧
      (∀ y, |f y| ≤ 1) ∧
      (∫ y, |V y - f y| ^ 2 ∂A.prefixModel.M B) < ε

end ArithmeticShiftLaws.D3FiniteReadingsSpec
