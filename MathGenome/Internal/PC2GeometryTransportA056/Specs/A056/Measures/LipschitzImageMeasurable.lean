import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.HausdorffData

open MeasureTheory
open scoped NNReal

namespace A056.LipschitzImageMeasurableSpec

def H_image_eq_zero_of_locallyLipschitzOn : Prop :=
  ∀ {m n : ℕ} {U B : Set (E m)} {f : E m → E n},
    LocallyLipschitzOn U f → B ⊆ U →
    euclideanVolume m B = 0 → H m (f '' B) = 0

def nullMeasurableSet_image_of_locallyLipschitzOn : Prop :=
  ∀ {m n : ℕ} {U B : Set (E m)} {f : E m → E n},
    LocallyLipschitzOn U f → B ⊆ U →
    NullMeasurableSet B (euclideanVolume m) → NullMeasurableSet (f '' B) (H m)

def H_image_eq_zero_of_lipschitzOnWith : Prop :=
  ∀ {m n : ℕ} {U B : Set (E m)} {f : E m → E n} {L : ℝ≥0},
    LipschitzOnWith L f U → B ⊆ U →
    euclideanVolume m B = 0 → H m (f '' B) = 0

def nullMeasurableSet_image_of_lipschitzOnWith : Prop :=
  ∀ {m n : ℕ} {U B : Set (E m)} {f : E m → E n} {L : ℝ≥0},
    LipschitzOnWith L f U → B ⊆ U →
    NullMeasurableSet B (euclideanVolume m) → NullMeasurableSet (f '' B) (H m)

end A056.LipschitzImageMeasurableSpec
