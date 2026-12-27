import Mathlib.MeasureTheory.Integral.Bochner.Set

open MeasureTheory
universe u v

namespace Specs.JointAnalysis.AN03.UnionFunctional

def exists_functional : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] (μ : Measure X)
    {ι : Type v} (A : ι → Set X), (∀ i, MeasurableSet (A i)) →
    let S := fun f : Lp ℝ 1 μ =>
      ⨆ t : Finset ι, ∫ x in ⋃ i ∈ t, A i, f x ∂μ
    let P := fun f : Lp ℝ 1 μ => ∀ᵐ x ∂μ, 0 ≤ f x
    ∃ L : Lp ℝ 1 μ →L[ℝ] ℝ, ‖L‖ ≤ 1 ∧
      (∀ f, P f → L f = S f ∧ 0 ≤ L f ∧ L f ≤ ∫ x, f x ∂μ) ∧
      (∀ a b, P a → P b → S (a + b) = S a + S b ∧ L (a - b) = S a - S b) ∧
      (∀ f, L f = S (Lp.posPart f) - S (Lp.negPart f) ∧
        |L f| ≤ ∫ x, |f x| ∂μ)

end Specs.JointAnalysis.AN03.UnionFunctional
