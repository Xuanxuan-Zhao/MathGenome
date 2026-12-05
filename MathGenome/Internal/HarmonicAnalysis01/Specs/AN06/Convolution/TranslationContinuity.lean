import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Convolution.Definitions

/-! Translation continuity, the first conclusion of AN06-C02-02. -/

open Filter MeasureTheory
open scoped ENNReal Topology
open Specs.AN06.Fourier (Euclidean)

namespace Specs.AN06.Convolution

noncomputable section

universe u

def lpTranslateType : Type (u + 1) :=
  ∀ {d : ℕ} {E : Type u} [NormedAddCommGroup E] {p : ℝ≥0∞},
    Euclidean d → Lp E p (volume : Measure (Euclidean d)) →
      Lp E p (volume : Measure (Euclidean d))

/-- Translation of a Lebesgue `Lp` class by the shift `x ↦ x - y`. -/
def lpTranslate : lpTranslateType.{u} := fun y f =>
  Lp.compMeasurePreserving (fun x => x - y) (measurePreserving_sub_right volume y) f

def lpTranslateAeType : Prop :=
  ∀ {d : ℕ} {E : Type u} [NormedAddCommGroup E] {p : ℝ≥0∞}
    (y : Euclidean d) (f : Lp E p (volume : Measure (Euclidean d))),
    (lpTranslate y f : Euclidean d → E) =ᵐ[volume] translate y (f : Euclidean d → E)

def normLpTranslateType : Prop :=
  ∀ {d : ℕ} {E : Type u} [NormedAddCommGroup E] {p : ℝ≥0∞}
    (y : Euclidean d) (f : Lp E p (volume : Measure (Euclidean d))),
    ‖lpTranslate y f‖ = ‖f‖

def lpTranslationNormTendstoZeroType : Prop :=
  ∀ {d : ℕ} {E : Type u} [NormedAddCommGroup E] {p : ℝ≥0∞} [Fact (1 ≤ p)],
    1 ≤ d → p < ∞ → ∀ f : Lp E p (volume : Measure (Euclidean d)),
      Tendsto (fun y : Euclidean d => ‖lpTranslate y f - f‖) (𝓝 0) (𝓝 0)

end

end Specs.AN06.Convolution
