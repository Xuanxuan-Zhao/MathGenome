import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Maximal.Balls

/-! The centered Hardy–Littlewood estimates in AN06-C03-01. -/

open MeasureTheory Metric
open scoped ENNReal NNReal

namespace Specs.AN06.Maximal

universe v

def centeredBallMaximalMeasurableType : Prop :=
  ∀ (d : ℕ), 0 < d → ∀ {F : Type v} [NormedAddCommGroup F]
    (f : Fourier.Euclidean d → F), Measurable (centeredBallMaximal f)

def centeredBallMaximalWeakOneType : Prop :=
  ∀ (d : ℕ), 0 < d → ∀ {F : Type v} [NormedAddCommGroup F]
    (f : Fourier.Euclidean d → F), Integrable f volume → ∀ a : ℝ, 0 < a →
      volume {x | ENNReal.ofReal a < centeredBallMaximal f x} ≤
        (5 : ℝ≥0∞) ^ d * ENNReal.ofReal (∫ x, ‖f x‖) / ENNReal.ofReal a

/-- The estimate controls the extended moment and gives an almost everywhere
finite real representative with the same norm bound. -/
def centeredBallMaximalStrongFiniteType : Prop :=
  ∀ (d : ℕ), 0 < d → ∀ (p : ℝ), 1 < p → ∃ C : ℝ≥0,
    ∀ {F : Type v} [NormedAddCommGroup F] (f : Fourier.Euclidean d → F),
      MemLp f (ENNReal.ofReal p) volume →
      (∫⁻ x, centeredBallMaximal f x ^ p) ^ (1 / p) ≤
          (C : ℝ≥0∞) * eLpNorm f (ENNReal.ofReal p) volume ∧
      (∀ᵐ x ∂volume, centeredBallMaximal f x < ∞) ∧
      MemLp (fun x => (centeredBallMaximal f x).toReal) (ENNReal.ofReal p) volume ∧
      eLpNorm (fun x => (centeredBallMaximal f x).toReal) (ENNReal.ofReal p) volume ≤
          (C : ℝ≥0∞) * eLpNorm f (ENNReal.ofReal p) volume

def centeredBallMaximalStrongInfinityType : Prop :=
  ∀ (d : ℕ), 0 < d → ∀ {F : Type v} [NormedAddCommGroup F]
    (f : Fourier.Euclidean d → F), MemLp f ∞ volume →
      essSup (centeredBallMaximal f) volume ≤ eLpNorm f ∞ volume

/-- The indicator of the open unit ball has an infinite maximal integral. -/
def centeredBallMaximalNotStrongOneType : Prop :=
  ∀ (d : ℕ), 0 < d →
    let f : Fourier.Euclidean d → ℝ := (ball 0 1).indicator (fun _ => 1)
    Integrable f volume ∧ (∫⁻ x, centeredBallMaximal f x) = ∞

end Specs.AN06.Maximal
