import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MCheeger
import Mathlib.Topology.Semicontinuity.Basic

open Filter MeasureTheory
open scoped ENNReal Topology

namespace Specs.Geo05.MRelaxation

open Specs.Geo05.MCheeger

universe u

variable {X : Type u} [MetricSpace X] [CompactSpace X] [MeasurableSpace X]
  [BorelSpace X] (m : Measure X) [IsProbabilityMeasure m]

def cheegerBallRelaxationType :=
  ∀ {X : Type u} [MetricSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] (m : Measure X) [IsProbabilityMeasure m], Lp ℝ 2 m → ℝ≥0∞

/-- At each positive radius take the infimum over Lipschitz representatives
whose classes lie in the open ball, then take the supremum over radii. -/
noncomputable def cheegerBallRelaxationValue (v : Lp ℝ 2 m) : ℝ≥0∞ :=
  ⨆ (δ : ℝ) (_ : 0 < δ),
    ⨅ (f : RealLipschitzValue X) (_ : dist (lipschitzToL2Value m f) v < δ),
      lipschitzEnergyValue m f

def cheegerEnergy_eq_ballRelaxationType : Prop :=
  ∀ {X : Type u} [MetricSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] (m : Measure X) [IsProbabilityMeasure m] (v : Lp ℝ 2 m),
    cheegerEnergyValue m v = cheegerBallRelaxationValue m v

def lowerSemicontinuous_cheegerEnergyType : Prop :=
  ∀ {X : Type u} [MetricSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] (m : Measure X) [IsProbabilityMeasure m],
    LowerSemicontinuous (cheegerEnergyValue m)

def cheegerEnergy_le_lipschitzEnergyType : Prop :=
  ∀ {X : Type u} [MetricSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] (m : Measure X) [IsProbabilityMeasure m] (f : RealLipschitzValue X),
    cheegerEnergyValue m (lipschitzToL2Value m f) ≤ lipschitzEnergyValue m f

def le_cheegerEnergy_of_lowerSemicontinuousType : Prop :=
  ∀ {X : Type u} [MetricSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] (m : Measure X) [IsProbabilityMeasure m] (F : Lp ℝ 2 m → ℝ≥0∞),
    LowerSemicontinuous F →
    (∀ f : RealLipschitzValue X, F (lipschitzToL2Value m f) ≤ lipschitzEnergyValue m f) →
    ∀ v : Lp ℝ 2 m, F v ≤ cheegerEnergyValue m v

def exists_cheegerEnergy_recoveryType : Prop :=
  ∀ {X : Type u} [MetricSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] (m : Measure X) [IsProbabilityMeasure m] (v : Lp ℝ 2 m),
    cheegerEnergyValue m v < ⊤ →
    ∃ f : ℕ → RealLipschitzValue X,
      Tendsto (fun n => lipschitzToL2Value m (f n)) atTop (𝓝 v) ∧
      Tendsto (fun n => lipschitzEnergyValue m (f n)) atTop (𝓝 (cheegerEnergyValue m v))

end Specs.Geo05.MRelaxation
