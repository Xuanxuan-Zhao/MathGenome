import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.DensityData
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.Prod

open MeasureTheory Filter
open scoped ENNReal

namespace A056.RadonRestrictionSpec

def representative : Prop :=
  ∀ {n m : ℕ} {S : Set (E n)},
    MeasurableSet[(H (X := E n) m).toOuterMeasure.caratheodory] S →
    IsLocallyFiniteMeasure ((H m).restrict S) →
    ∃ B : Set (E n), S ⊆ B ∧ MeasurableSet B ∧ H m (B \ S) = 0 ∧
      (H m).restrict B = (H m).restrict S

def regular : Prop :=
  ∀ {n m : ℕ} {S : Set (E n)}, IsLocallyFiniteMeasure ((H m).restrict S) →
    Measure.Regular ((H m).restrict S) ∧ Measure.InnerRegular ((H m).restrict S)

def ballMass : Prop :=
  ∀ {n : ℕ} (μ : Measure (E n)) [IsLocallyFiniteMeasure μ],
    Measurable (fun p : E n × ℝ => μ (Metric.ball p.1 p.2))

def rationalFormula : Prop :=
  ∀ {n : ℕ} (m : ℕ) (μ : Measure (E n)) (x : E n),
    upperDensity m μ x =
      ⨅ (a : ℚ) (_ : 0 < (a : ℝ)), ⨆ (q : ℚ) (_ : (q : ℝ) ∈ Set.Ioo 0 (a : ℝ)),
        densityRatio m μ x q

def measurableUpper : Prop :=
  ∀ {n : ℕ} (m : ℕ) (μ : Measure (E n)) [IsLocallyFiniteMeasure μ],
    Measurable (upperDensity m μ)

def measurableSetUpper : Prop :=
  ∀ {n m : ℕ} {S : Set (E n)}, IsLocallyFiniteMeasure ((H m).restrict S) →
    Measurable (setUpperDensity m S)

end A056.RadonRestrictionSpec
