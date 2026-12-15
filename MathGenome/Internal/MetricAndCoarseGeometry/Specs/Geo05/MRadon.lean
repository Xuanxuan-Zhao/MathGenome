import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MEntropy
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

open MeasureTheory
open scoped ENNReal

namespace Specs.Geo05

universe u

def entropyDensity_decomposition : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] (μ m : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure m],
    μ = m.withDensity (fun x ↦ ENNReal.ofReal (entropyDensity μ m x)) + entropySingularPart μ m

def entropySingularPart_carrier : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] (μ m : Measure X),
    ∃ A : Set X, MeasurableSet A ∧ m A = 0 ∧ entropySingularPart μ m Aᶜ = 0

def integrable_entropyDensity : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] (μ m : Measure X) [IsFiniteMeasure μ],
    Integrable (entropyDensity μ m) m

def integral_entropyDensity_le_one : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] (μ m : Measure X) [IsProbabilityMeasure μ],
    (∫ x, entropyDensity μ m x ∂m) ≤ 1

def integrable_entropyDensity_rpow : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] (μ m : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure m] (p : ℝ), 0 < p → p < 1 →
    Integrable (fun x ↦ entropyDensity μ m x ^ p) m

def withDensity_entropyDensity_eq : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] (μ m : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure m], μ ≪ m →
    m.withDensity (fun x ↦ ENNReal.ofReal (entropyDensity μ m x)) = μ

def entropyDensity_pos_ae : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] (μ m : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure m], μ ≪ m →
    ∀ᵐ x ∂μ, 0 < entropyDensity μ m x ∧ μ.rnDeriv m x < ∞

def integral_entropyDensity_rpow_sub_one : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] (μ m : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure m], μ ≪ m →
    ∀ (p : ℝ), 0 < p → p < 1 →
      Integrable (fun x ↦ entropyDensity μ m x ^ (p - 1)) μ ∧
        (∫ x, entropyDensity μ m x ^ (p - 1) ∂μ) = ∫ x, entropyDensity μ m x ^ p ∂m

def integral_entropyDensity_rpow_sub_one_congr : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] (μ m : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure m], μ ≪ m →
    ∀ (p : ℝ), 0 < p → p < 1 →
    ∀ {f : X → ℝ}, f =ᵐ[μ] (fun x ↦ entropyDensity μ m x ^ (p - 1)) →
      Integrable f μ ∧ (∫ x, f x ∂μ) = ∫ x, entropyDensity μ m x ^ p ∂m

end Specs.Geo05
