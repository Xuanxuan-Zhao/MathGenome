import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.RectifiableData

open MeasureTheory Filter
open scoped ENNReal Topology

namespace A056.RectifiableMeasureSpec

def flatImpliesRectifiable : Prop :=
  ∀ {n m : ℕ}, 1 ≤ m → m ≤ n →
    ∀ (μ : Measure (E n)) [IsLocallyFiniteMeasure μ],
    (∀ᵐ x ∂μ, ∃ P : G n m, ∃ c : ℝ≥0∞, 0 < c ∧ c < ∞ ∧
      tendstoOnCompactTests (blowUp m μ x) (𝓝[>] 0)
        (c • (H m).restrict (planeSubspace P : Set (E n)))) →
    (∃ A : ℕ → Set (E n), (∀ i, MeasurableSet (A i) ∧ CountablyRectifiable m (A i)) ∧
      μ (⋃ i, A i)ᶜ = 0) ∧ μ ≪ H m

end A056.RectifiableMeasureSpec
