import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.HausdorffData

open scoped ENNReal NNReal

namespace A056.ImageEstimateSpec

def c_pos : Prop := ∀ s : ℝ, 0 < c s
def c_lt_top : Prop := ∀ s : ℝ, c s < ∞

universe u v

def H_image_le_holder : Prop :=
  ∀ {X : Type u} {Y : Type v} [EMetricSpace X] [EMetricSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
    {f : X → Y} {A : Set X} {L α : ℝ≥0} {s : ℝ},
    HolderOnWith L α f A → 0 < α → 0 ≤ s →
    H (s / α) (f '' A) ≤ c (s / α) / c s * (L : ℝ≥0∞) ^ (s / (α : ℝ)) * H s A

def H_image_le_lipschitz : Prop :=
  ∀ {X : Type u} {Y : Type v} [EMetricSpace X] [EMetricSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
    {f : X → Y} {A : Set X} {L : ℝ≥0} {s : ℝ},
    LipschitzOnWith L f A → 0 ≤ s → H s (f '' A) ≤ (L : ℝ≥0∞) ^ s * H s A

end A056.ImageEstimateSpec
