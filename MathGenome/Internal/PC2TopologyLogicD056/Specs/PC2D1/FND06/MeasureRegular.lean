import Mathlib.Topology.MetricSpace.Polish
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.NullMeasurable
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite

open MeasureTheory
open scoped ENNReal

namespace Specs.PC2D1.FND06

universe u

def finiteBorelTight : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (ε : ℝ≥0∞), 0 < ε →
    ∃ K : Set X, IsCompact K ∧ μ Kᶜ < ε

def compactInnerRegular : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {s : Set X}, NullMeasurableSet s μ →
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set X, K ⊆ s ∧ IsCompact K ∧ μ (s \ K) < ε

def universalMeasurabilityTests : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] (s : Set X),
    (∀ μ : Measure X, IsProbabilityMeasure μ → NullMeasurableSet s μ) ↔
    (∀ μ : Measure X, SigmaFinite μ → NullMeasurableSet s μ)

end Specs.PC2D1.FND06
