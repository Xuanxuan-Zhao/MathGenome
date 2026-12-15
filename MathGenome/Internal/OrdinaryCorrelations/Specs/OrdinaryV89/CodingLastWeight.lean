import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingPropagation

open Filter MeasureTheory
open scoped Topology

namespace OrdinaryV89.CodingLastWeightSpec

open CodingModelSpec CodingCodeSpec CodingObservableSpec CodingPropagationSpec
open CodingTableSpec CodingTestsSpec

noncomputable section

universe u

/-- The final-row discrepancy remains small when weighted by any test family,
using the phases of the first draw in the conditional pair. -/
def weightedFinalStatement : Prop :=
  ∀ (κ : ℝ) (hκ : 0 < κ), κ < 1 → ∀ B : ℕ, validBase B →
    ∀ E : Finset ℕ, validDilates E →
    ∀ {Ω : Type u} [MeasurableSpace Ω] {P : PrefixModel Ω}
    {length : ℕ → ℕ+} (O : Observable P) (L : ∀ n, Block P (length n)),
    absoluteCode O L κ →
    ∀ ν : ∀ n, Table κ (length n).val → Measure (Ω × Ω),
    (∀ n a, TableCoupling O a hκ (L n).T (ν n a)) →
    ∀ A : TestFamily,
      Tendsto (fun n => tableAverage fun a : Table κ (length n).val =>
        let j := lastLevel hκ
        ∑ p : D a j, ((D a j).card : ℝ)⁻¹ *
          (∫ x, rowGap (L n) O (CodingFamilySamplingSpec.rowScale a)
            ⟨p.val.val, p.val.property.pos⟩
            (CodingAveragedWeightsSpec.weight (testPrimes B (scale a) A)) x ∂ν n a))
        atTop (𝓝 0)

end

end OrdinaryV89.CodingLastWeightSpec
