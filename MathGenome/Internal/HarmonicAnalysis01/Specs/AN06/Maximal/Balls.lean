import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Fourier.Euclidean
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! The ball averages and maximal functions in AN06-C03-01 use Euclidean
Lebesgue measure and retain possibly infinite values. -/

open MeasureTheory Metric
open scoped ENNReal

namespace Specs.AN06.Maximal

noncomputable section

universe v

def ballAverageType : Type (v + 1) :=
  ∀ {d : ℕ} {F : Type v} [NormedAddCommGroup F],
    (Fourier.Euclidean d → F) → Fourier.Euclidean d → ℝ → ℝ≥0∞

def ballAverage : ballAverageType.{v} := fun f c r =>
  (∫⁻ y in ball c r, ‖f y‖ₑ) / volume (ball c r)

def ballMaximalType : Type (v + 1) :=
  ∀ {d : ℕ} {F : Type v} [NormedAddCommGroup F],
    (Fourier.Euclidean d → F) → Fourier.Euclidean d → ℝ≥0∞

def centeredBallMaximal : ballMaximalType.{v} := fun f x =>
  ⨆ r : ℝ, ⨆ (_ : 0 < r), ballAverage f x r

def uncenteredBallMaximal : ballMaximalType.{v} := fun f x =>
  ⨆ c, ⨆ r : ℝ, ⨆ (_ : 0 < r), ⨆ (_ : x ∈ ball c r), ballAverage f c r

def ballAverageIntegralType : Prop :=
  ∀ {d : ℕ} {F : Type v} [NormedAddCommGroup F] (f : Fourier.Euclidean d → F),
    LocallyIntegrable f volume → ∀ (c : Fourier.Euclidean d) {r : ℝ}, 0 < r →
      ballAverage f c r =
        ENNReal.ofReal ((volume.real (ball c r))⁻¹ * ∫ y in ball c r, ‖f y‖)

def centeredBallMaximalIntegralType : Prop :=
  ∀ {d : ℕ} {F : Type v} [NormedAddCommGroup F] (f : Fourier.Euclidean d → F),
    LocallyIntegrable f volume → ∀ x,
      centeredBallMaximal f x =
        ⨆ r : ℝ, ⨆ (_ : 0 < r),
          ENNReal.ofReal ((volume.real (ball x r))⁻¹ * ∫ y in ball x r, ‖f y‖)

def uncenteredBallMaximalIntegralType : Prop :=
  ∀ {d : ℕ} {F : Type v} [NormedAddCommGroup F] (f : Fourier.Euclidean d → F),
    LocallyIntegrable f volume → ∀ x,
      uncenteredBallMaximal f x =
        ⨆ c, ⨆ r : ℝ, ⨆ (_ : 0 < r), ⨆ (_ : x ∈ ball c r),
          ENNReal.ofReal ((volume.real (ball c r))⁻¹ * ∫ y in ball c r, ‖f y‖)

def centeredBallMaximalCongrType : Prop :=
  ∀ {d : ℕ} {F : Type v} [NormedAddCommGroup F] {f g : Fourier.Euclidean d → F},
    f =ᵐ[volume] g → centeredBallMaximal f = centeredBallMaximal g

def uncenteredBallMaximalCongrType : Prop :=
  ∀ {d : ℕ} {F : Type v} [NormedAddCommGroup F] {f g : Fourier.Euclidean d → F},
    f =ᵐ[volume] g → uncenteredBallMaximal f = uncenteredBallMaximal g

end

end Specs.AN06.Maximal
