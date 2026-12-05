import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Geometry.Cubes
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Maximal.Balls

/-! Pointwise comparison of the Euclidean Hardy–Littlewood maximal operators. -/

open MeasureTheory Metric
open scoped ENNReal

namespace Specs.AN06.Maximal

noncomputable section

universe v

def centeredCubeMaximalType := ∀ {d : ℕ}, (Fourier.Euclidean d → ℂ) →
  Fourier.Euclidean d → ℝ≥0∞

def centeredCubeMaximal : centeredCubeMaximalType := fun f x =>
  ⨆ ℓ : {ℓ : ℝ // 0 < ℓ}, Geometry.absAverageValue f (x, ℓ)

def centeredBallMaximalLeUncenteredType : Prop :=
  ∀ {d : ℕ} {F : Type v} [NormedAddCommGroup F] (f : Fourier.Euclidean d → F) x,
    centeredBallMaximal f x ≤ uncenteredBallMaximal f x

def uncenteredBallMaximalLeCenteredType : Prop :=
  ∀ {d : ℕ} {F : Type v} [NormedAddCommGroup F] (f : Fourier.Euclidean d → F) x,
    uncenteredBallMaximal f x ≤ (2 : ℝ≥0∞) ^ d * centeredBallMaximal f x

def centeredCubeMaximalLeUncenteredType : Prop :=
  ∀ {d : ℕ} (f : Fourier.Euclidean d → ℂ) x,
    centeredCubeMaximal f x ≤ Geometry.cubeMaximalValue f x

/-- The uncentered operator for either shape is bounded by a dimension-dependent
multiple of the centered operator for the other shape. -/
def ballCubeMaximalComparisonType : Prop :=
  ∀ {d : ℕ}, 1 ≤ d →
    ∃ A B : ℝ≥0∞, 0 < A ∧ A < ∞ ∧ 0 < B ∧ B < ∞ ∧
      ∀ (f : Fourier.Euclidean d → ℂ) x,
        uncenteredBallMaximal f x ≤ A * centeredCubeMaximal f x ∧
        Geometry.cubeMaximalValue f x ≤ B * centeredBallMaximal f x

/-- The comparison used for the uncentered cube operator in Chapter 2. -/
def centeredBallCubeMaximalComparisonType : Prop :=
  ∀ {d : ℕ}, 1 ≤ d →
    ∃ A B : ℝ≥0∞, 0 < A ∧ A < ∞ ∧ 0 < B ∧ B < ∞ ∧
      ∀ (f : Fourier.Euclidean d → ℂ) x,
        centeredBallMaximal f x ≤ A * Geometry.cubeMaximalValue f x ∧
        Geometry.cubeMaximalValue f x ≤ B * centeredBallMaximal f x

def ballAverageClosedBallType : Prop :=
  ∀ {d : ℕ} {F : Type v} [NormedAddCommGroup F] (f : Fourier.Euclidean d → F)
    (c : Fourier.Euclidean d) {r : ℝ}, 0 < r →
      ballAverage f c r =
        (∫⁻ y in closedBall c r, ‖f y‖ₑ) / volume (closedBall c r)

def centeredBallMaximalClosedBallType : Prop :=
  ∀ {d : ℕ} {F : Type v} [NormedAddCommGroup F] (f : Fourier.Euclidean d → F) x,
    centeredBallMaximal f x =
      ⨆ r : ℝ, ⨆ (_ : 0 < r),
        (∫⁻ y in closedBall x r, ‖f y‖ₑ) / volume (closedBall x r)

def uncenteredBallMaximalClosedBallType : Prop :=
  ∀ {d : ℕ} {F : Type v} [NormedAddCommGroup F] (f : Fourier.Euclidean d → F) x,
    uncenteredBallMaximal f x =
      ⨆ c, ⨆ r : ℝ, ⨆ (_ : 0 < r), ⨆ (_ : x ∈ closedBall c r),
        (∫⁻ y in closedBall c r, ‖f y‖ₑ) / volume (closedBall c r)

def cubeAbsAverageIntegralType : Prop :=
  ∀ {d : ℕ} (f : Fourier.Euclidean d → ℂ),
    LocallyIntegrable f volume → ∀ Q : Geometry.CubeValue d,
      Geometry.absAverageValue f Q =
        ENNReal.ofReal ((volume.real (Geometry.cubeSetValue Q))⁻¹ *
          ∫ y in Geometry.cubeSetValue Q, ‖f y‖)

def realToComplexAveragesType : Prop :=
  ∀ {d : ℕ} (f : Fourier.Euclidean d → ℝ),
    let g : Fourier.Euclidean d → ℂ := fun y => (f y : ℂ)
    (∀ (c : Fourier.Euclidean d) (r : ℝ), ballAverage g c r = ballAverage f c r) ∧
    (∀ Q : Geometry.CubeValue d,
      Geometry.absAverageValue g Q =
        (∫⁻ y in Geometry.cubeSetValue Q, ‖f y‖ₑ) / volume (Geometry.cubeSetValue Q))

end

end Specs.AN06.Maximal
