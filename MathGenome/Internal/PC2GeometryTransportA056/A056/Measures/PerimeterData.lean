import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.PerimeterData

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace A056.PerimeterData

abbrev characteristic : ∀ {n : ℕ}, Set (E n) → E n → ℝ :=
  @A056.characteristic

abbrev perimeter : ∀ {n : ℕ}, Set (E n) → Set (E n) → ℝ≥0∞ :=
  @A056.perimeter

abbrev HasLocallyFinitePerimeter : ∀ {n : ℕ}, Set (E n) → Set (E n) → Prop :=
  @A056.HasLocallyFinitePerimeter

abbrev superlevel : ∀ {n : ℕ}, Set (E n) → (E n → ℝ) → ℝ → Set (E n) :=
  @A056.superlevel

abbrev IsPerimeterMeasure : ∀ {n : ℕ} {Ω : Set (E n)}, Set (E n) → Measure Ω → Prop :=
  @A056.IsPerimeterMeasure

abbrev IsOutwardPolar : ∀ {n : ℕ} {Ω : Set (E n)}, Set (E n) → Measure Ω → (Ω → E n) → Prop :=
  @A056.IsOutwardPolar

abbrev polarAverage : ∀ {n : ℕ} {Ω : Set (E n)}, Measure Ω → (Ω → E n) → E n → ℝ → E n :=
  @A056.polarAverage

abbrev reducedBoundary : ∀ {n : ℕ} {Ω : Set (E n)}, Measure Ω → (Ω → E n) → Set (E n) :=
  @A056.reducedBoundary

abbrev reducedNormal : ∀ {n : ℕ} {Ω : Set (E n)}, Measure Ω → (Ω → E n) → E n → E n :=
  @A056.reducedNormal

abbrev essentialBoundary : ∀ {n : ℕ}, Set (E n) → Set (E n) → Set (E n) :=
  @A056.essentialBoundary

end A056.PerimeterData
