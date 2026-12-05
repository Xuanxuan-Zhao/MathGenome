import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Maximal.HardyLittlewood
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Geometry.Cubes
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Interpolation.Rearrangement

/-! Weak Lorentz bounds for the Euclidean maximal operator used in AN06-C05-03. -/

open MeasureTheory
open scoped ENNReal NNReal

namespace Specs.AN06.Maximal

universe u v

abbrev ExtendedWeakSizeType :=
  ∀ {X : Type u} [MeasurableSpace X], Measure X → ℝ → (X → ℝ≥0∞) → ℝ≥0∞

/-- The weak distribution size of a nonnegative function, including infinite
values at points where the maximal supremum diverges. -/
noncomputable def extendedWeakSizeValue : ExtendedWeakSizeType :=
  fun μ q g => ⨆ t : ℝ, ⨆ (_ : 0 < t),
    ENNReal.ofReal t * μ {x | ENNReal.ofReal t < g x} ^ (1 / q)

def locallyIntegrableOfWeakSizeLtTopType : Prop :=
  ∀ {d : ℕ} {F : Type v} [NormedAddCommGroup F]
    (q : ℝ) (_hq : 1 < q) (h : Fourier.Euclidean d → F),
    AEStronglyMeasurable h volume →
    _root_.AN06.Interpolation.RearrangementSpec.weakSizeValue volume q h < ∞ →
    LocallyIntegrable h volume

def centeredBallMaximalWeakLorentzType : Prop :=
  ∀ (d : ℕ), 0 < d → ∀ (q : ℝ), 1 < q →
    ∃ C : ℝ≥0, ∀ {F : Type v} [NormedAddCommGroup F]
      (h : Fourier.Euclidean d → F), AEStronglyMeasurable h volume →
      _root_.AN06.Interpolation.RearrangementSpec.weakSizeValue volume q h < ∞ →
      extendedWeakSizeValue volume q (centeredBallMaximal h) ≤
        (C : ℝ≥0∞) * _root_.AN06.Interpolation.RearrangementSpec.weakSizeValue volume q h ∧
      (∀ᵐ x ∂volume, centeredBallMaximal h x < ∞)

def cubeMaximalWeakLorentzType : Prop :=
  ∀ (d : ℕ), 0 < d → ∀ (q : ℝ), 1 < q →
    ∃ C : ℝ≥0, ∀ (h : Fourier.Euclidean d → ℂ), AEStronglyMeasurable h volume →
      _root_.AN06.Interpolation.RearrangementSpec.weakSizeValue volume q h < ∞ →
      extendedWeakSizeValue volume q (Geometry.cubeMaximalValue h) ≤
        (C : ℝ≥0∞) * _root_.AN06.Interpolation.RearrangementSpec.weakSizeValue volume q h ∧
      Measurable (Geometry.cubeMaximalValue h) ∧
      (∀ᵐ x ∂volume, Geometry.cubeMaximalValue h x < ∞)

end Specs.AN06.Maximal
