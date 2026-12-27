import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.C03_10
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.OrderedAdditivity
import Mathlib.MeasureTheory.VectorMeasure.Variation.Basic

open MeasureTheory
open scoped ENNReal

universe u v
namespace JointAnalysis.AN03.C03_10

variable {X : Type u} [MeasurableSpace X] {E : Type v} [NormedAddCommGroup E]
  (m : VectorMeasure X E)

theorem partition (A : Set X) (h : MeasurableSet A) :
    m.variation A = ⨆ P : Finpartition (⟨A,h⟩ : Subtype MeasurableSet),
      ∑ B ∈ P.parts, ENNReal.ofReal ‖m B‖ :=
  Variation.partition_formula m A h

theorem countable_additivity (A : ℕ → Set X) (ha : ∀ i, MeasurableSet (A i))
    (hd : Pairwise fun i j => Disjoint (A i) (A j)) :
    m.variation (⋃ i, A i) = ∑' i, m.variation (A i) :=
  measure_iUnion hd ha

theorem domination (A : Set X) : ENNReal.ofReal ‖m A‖ ≤ m.variation A := by
  rw [ofReal_norm]
  exact m.enorm_measure_le_variation A

theorem absolutelyContinuous_iff (μ : Measure X) :
    Variation.AbsolutelyContinuous m μ ↔ m.variation ≪ μ := by
  constructor
  · intro hm
    apply Measure.AbsolutelyContinuous.mk
    intro A ha hμ
    exact (VectorMeasure.variation_apply_eq_zero ha).mpr fun B hBA hb =>
      hm B hb (measure_mono_null hBA hμ)
  · intro hv A ha hμ
    exact (VectorMeasure.variation_apply_eq_zero ha).mp (hv hμ) A (Set.Subset.refl A) ha

theorem boundedVariation_iff :
    Variation.BoundedVariation m ↔ m.variation Set.univ < ∞ :=
  Iff.rfl

end JointAnalysis.AN03.C03_10
