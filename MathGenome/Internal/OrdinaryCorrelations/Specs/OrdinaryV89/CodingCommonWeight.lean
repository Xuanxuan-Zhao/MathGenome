import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingIndividual

open Filter MeasureTheory
open scoped Topology BigOperators

namespace OrdinaryV89.CodingCommonWeightSpec

open CodingModelSpec CodingCodeSpec CodingObservableSpec CodingTableSpec
open CodingPropagationSpec CodingTestsSpec CodingRowsSpec CodingPhaseSpec CodingIndividualSpec

noncomputable section

universe u

/-- Mean weighted error of a single word over the indicated family of rows. -/
def commonError {Ω : Type u} [MeasurableSpace Ω] {P : PrefixModel Ω}
    {κ : ℝ} {N : ℕ+} (L : Block P N) (O : Observable P)
    (a : Table κ N.val) (B : ℕ) (A : TestFamily) (d : ℕ+) (g : Word a Ω) : ℝ :=
  letI : NeZero (N.val * scale a) :=
    ⟨Nat.mul_ne_zero N.property.ne' (by unfold scale; positivity)⟩
  ∑ v : ↥(testPrimes B (scale a) A), ((testPrimes B (scale a) A).card : ℝ)⁻¹ *
    (∫ y, (letI : NeZero (d.val * v.val.val) :=
      ⟨Nat.mul_ne_zero d.property.ne' v.val.property.ne_zero⟩
      rowAverage ℝ (N.val * scale a) (d.val * v.val.val) (P.z y) fun i =>
        blockWeight L (P.z y + (i.val : ProfiniteInt)) *
          |word O (N.val * scale a) y i - g y i|) ∂longMeasure (P := P) a L.T)

/-- The selected tables admit one bounded word determined by their background
and message, predicting the letters on all the required weighted test rows. -/
def commonStatement : Prop :=
  ∀ (κ : ℝ) (hκ : 0 < κ), κ < 1 → ∀ B : ℕ, validBase B →
    ∀ E : Finset ℕ, validDilates E →
    ∀ {Ω : Type u} [MeasurableSpace Ω] {P : PrefixModel Ω}
      {length : ℕ → ℕ+} (O : Observable P) (L : ∀ n, Block P (length n)),
      absoluteCode O L κ →
      ∃ (n₀ : ℕ) (a : ∀ n, n₀ ≤ n → Table κ (length n).val)
        (g : ∀ n (h : n₀ ≤ n), Word (a n h) Ω),
        (∀ n h, ReadableWord O (a n h) hκ (g n h) ∧ ∀ y i, |g n h y i| ≤ 1) ∧
        ∀ (A : TestFamily), A ≠ .tst → ∀ (d : ℕ+), d.val ∈ testDilates E A →
          Tendsto (fun n => if h : n₀ ≤ n then
            commonError (L n) O (a n h) B A d (g n h) else 0) atTop (𝓝 0)

end

end OrdinaryV89.CodingCommonWeightSpec
