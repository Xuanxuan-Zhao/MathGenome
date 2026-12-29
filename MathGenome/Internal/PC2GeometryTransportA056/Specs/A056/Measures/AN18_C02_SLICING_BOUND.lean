import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.FiberData

open MeasureTheory
open scoped ENNReal NNReal
namespace A056.SlicingSpec

def bound : Prop :=
  ∀ {n k : ℕ} (hk : 1 ≤ k) (l : ℕ) {U : Set (E n)} {f : E n → E k} {L : ℝ≥0},
    LipschitzOnWith L f U →
    upperIntegral (lebesgueVolume k) (fun y => H l (fiber U f y)) ≤
      ω k * ω l / ω (k + l) * (L : ℝ≥0∞) ^ k * H (↑(k + l) : ℝ) U

def zero : Prop :=
  ∀ {n k : ℕ} (hk : 1 ≤ k) (l : ℕ) {U : Set (E n)} {f : E n → E k},
    LipschitzOnWith 0 f U →
    upperIntegral (lebesgueVolume k) (fun y => H l (fiber U f y)) = 0

end A056.SlicingSpec
