import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.DiameterLimit
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.ImageEstimate

open MeasureTheory
open scoped ENNReal NNReal

namespace A056.HausdorffSpec
universe u v

def diameter_and_image : Prop :=
  HausdorffDataSpec.c_natCast ∧ HausdorffDataSpec.c_of_not_natCast ∧
  DiameterLimitSpec.tendsto_HContent.{u} ∧ DiameterLimitSpec.H_isMetric.{u} ∧
  DiameterLimitSpec.H_borel_le_caratheodory.{u} ∧ DiameterLimitSpec.H_borel_hull.{u} ∧
  DiameterLimitSpec.H_zero.{u} ∧ ImageEstimateSpec.H_image_le_holder.{u,v} ∧
  ImageEstimateSpec.H_image_le_lipschitz.{u,v}

def diameterCost_zero : Prop :=
  ∀ {X : Type u} [EMetricSpace X] (A : Set X), A.Nonempty → diameterCost 0 A = 1

def H_of_lt_dimH : Prop :=
  ∀ {X : Type u} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {A : Set X} {s : ℝ≥0}, (s : ℝ≥0∞) < dimH A → H s A = ∞

def H_of_dimH_lt : Prop :=
  ∀ {X : Type u} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {A : Set X} {s : ℝ≥0}, dimH A < (s : ℝ≥0∞) → H s A = 0

def dimH_countable_union : Prop :=
  ∀ {X : Type u} [EMetricSpace X] {ι : Type v} [Countable ι] (A : ι → Set X),
    dimH (⋃ i, A i) = ⨆ i, dimH (A i)

def dimH_lipschitz_image : Prop :=
  ∀ {X : Type u} {Y : Type v} [EMetricSpace X] [EMetricSpace Y]
    {f : X → Y} {A : Set X} {L : ℝ≥0}, LipschitzOnWith L f A → dimH (f '' A) ≤ dimH A

def dimH_small_image : Prop :=
  ∀ {X : Type u} {Y : Type v} [EMetricSpace Y]
    {f : X → Y} {A : Set X}, (f '' A).Subsingleton → dimH (f '' A) = 0

end A056.HausdorffSpec
