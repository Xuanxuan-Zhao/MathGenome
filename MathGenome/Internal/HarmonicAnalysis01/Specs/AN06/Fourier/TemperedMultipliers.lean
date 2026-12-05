import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Fourier.Euclidean
import Mathlib.Analysis.Distribution.FourierMultiplier

/-!
# Tempered Fourier conventions for AN-06

The test space and Lebesgue measure are those of the Euclidean Fourier
conventions. A tempered distribution is a continuous complex-linear
functional on the tests, with the topology of pointwise testing.
-/

open MeasureTheory
open scoped ENNReal FourierTransform Topology

namespace Specs.AN06.Fourier.Tempered

noncomputable section

def distributionType : Type 1 := ℕ → Type

abbrev Distribution : distributionType := fun d => TemperedDistribution (Euclidean d) ℂ

def fourierType : Type := (d : ℕ) → Distribution d ≃L[ℂ] Distribution d

def fourier : fourierType := fun d => FourierTransform.fourierCLE ℂ (Distribution d)

def multiplyType : Type :=
  ∀ {d : ℕ}, (Euclidean d → ℂ) → (Distribution d →L[ℂ] Distribution d)

def multiply : multiplyType := fun m => TemperedDistribution.smulLeftCLM ℂ m

def multiplierType : Type :=
  ∀ {d : ℕ}, (Euclidean d → ℂ) → (Distribution d →L[ℂ] Distribution d)

def multiplier : multiplierType := fun m => TemperedDistribution.fourierMultiplierCLM ℂ m

def regularLpType : Type :=
  ∀ {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)],
    Lp ℂ p (volume : Measure (Euclidean d)) →L[ℂ] Distribution d

def regularLp : regularLpType :=
  fun {d} {p} [_] => Lp.toTemperedDistributionCLM ℂ (volume : Measure (Euclidean d)) p

def hasLpRepresentativeType : Type :=
  ∀ {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)], Distribution d → Prop

def HasLpRepresentative : hasLpRepresentativeType :=
  fun {d} p [_] u => ∃ f : Lp ℂ p (volume : Measure (Euclidean d)), regularLp f = u

def regularFunctionType : Type :=
  ∀ {d : ℕ} {f : Euclidean d → ℂ}, f.HasTemperateGrowth → Distribution d

def regularFunction : regularFunctionType :=
  fun {d} {_} hf => hf.toTemperedDistribution (volume : Measure (Euclidean d))

def laplacianType : Type := (d : ℕ) → Distribution d →L[ℂ] Distribution d

def laplacian : laplacianType := fun d => LineDeriv.laplacianCLM ℂ (Euclidean d) (Distribution d)

def tendstoIffType : Prop :=
  ∀ {d : ℕ} {ι : Type*} {l : Filter ι} {u : ι → Distribution d} {v : Distribution d},
    Filter.Tendsto u l (𝓝 v) ↔
      ∀ φ : Schwartz d, Filter.Tendsto (fun i => u i φ) l (𝓝 (v φ))

def fourierApplyType : Prop := ∀ {d : ℕ} (u : Distribution d) (φ : Schwartz d),
  fourier d u φ = u (schwartzFourier d φ)

def fourierInvApplyType : Prop := ∀ {d : ℕ} (u : Distribution d) (φ : Schwartz d),
  (fourier d).symm u φ = u ((schwartzFourier d).symm φ)

def multiplyApplyType : Prop :=
  ∀ {d : ℕ} (m : Euclidean d → ℂ) (u : Distribution d) (φ : Schwartz d),
    multiply m u φ = u (SchwartzMap.smulLeftCLM ℂ m φ)

def schwartzMultiplyApplyType : Prop :=
  ∀ {d : ℕ} {m : Euclidean d → ℂ} (_hm : m.HasTemperateGrowth)
    (φ : Schwartz d) (x : Euclidean d),
    SchwartzMap.smulLeftCLM ℂ m φ x = m x * φ x

def multiplierApplyType : Prop := ∀ {d : ℕ} (m : Euclidean d → ℂ) (u : Distribution d),
  multiplier m u = (fourier d).symm (multiply m (fourier d u))

def regularLpApplyType : Prop :=
  ∀ {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : Lp ℂ p (volume : Measure (Euclidean d))) (φ : Schwartz d),
    regularLp f φ = ∫ x, φ x * f x ∂volume

def regularLpInjectiveType : Prop := ∀ {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)],
  Function.Injective (regularLp (d := d) (p := p))

def hasLpRepresentativeIffExistsUniqueType : Prop :=
  ∀ {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : Distribution d),
    HasLpRepresentative p u ↔ ∃! f : Lp ℂ p (volume : Measure (Euclidean d)), regularLp f = u

def regularFunctionApplyType : Prop :=
  ∀ {d : ℕ} {f : Euclidean d → ℂ} (hf : f.HasTemperateGrowth) (φ : Schwartz d),
    regularFunction hf φ = ∫ x, φ x * f x ∂volume

def regularLpEqIffType : Prop := ∀ {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : Lp ℂ p (volume : Measure (Euclidean d))) (u : Distribution d),
  regularLp f = u ↔ ∀ φ : Schwartz d, (∫ x, φ x * f x ∂volume) = u φ

def regularFunctionEqIffType : Prop :=
  ∀ {d : ℕ} {f : Euclidean d → ℂ} (hf : f.HasTemperateGrowth) (u : Distribution d),
    regularFunction hf = u ↔ ∀ φ : Schwartz d, (∫ x, φ x * f x ∂volume) = u φ

def regularLpToLpType : Prop := ∀ {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (f : Schwartz d),
  regularLp (f.toLp p volume) = (f : Distribution d)

open Laplacian in
def laplacianApplyType : Prop := ∀ {d : ℕ} (u : Distribution d) (φ : Schwartz d),
  laplacian d u φ = u (Δ φ)

def laplacianEqMultiplierType : Prop := ∀ {d : ℕ} (u : Distribution d),
  laplacian d u = -(2 * (Real.pi : ℂ)) ^ 2 •
    multiplier (fun ξ : Euclidean d => Complex.ofReal (‖ξ‖ ^ 2)) u

end

end Specs.AN06.Fourier.Tempered
