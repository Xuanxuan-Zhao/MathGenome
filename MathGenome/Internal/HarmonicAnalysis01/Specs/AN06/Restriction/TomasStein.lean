import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Restriction.SphereGeometry

open MeasureTheory
open scoped ENNReal

namespace Specs.AN06.Restriction.TomasStein

open Specs.AN06.Fourier (Euclidean Schwartz integralFourier)

/-- Pointwise restriction of the ordinary Fourier transform of a Schwartz function. -/
noncomputable def fourierOnSphere {n : ℕ} (F : Schwartz n) (ω : UnitSphere n) : ℂ :=
  integralFourier (F : Euclidean n → ℂ) ω.val

/-- The Schwartz restriction estimate holds exactly up to the Tomas–Stein endpoint. -/
def restrictionRangeType : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (p : ℝ≥0∞) (_ : 1 ≤ p),
    (∃ C : ℝ, 0 < C ∧ ∀ F : Schwartz n,
      MemLp (fourierOnSphere F) 2 (surfaceMeasure n) ∧
      (eLpNorm (fourierOnSphere F) 2 (surfaceMeasure n)).toReal ≤
        C * (eLpNorm (F : Euclidean n → ℂ) p volume).toReal) ↔
      p ≤ ENNReal.ofReal (2 * ((n : ℝ) + 1) / ((n : ℝ) + 3))

/-- The unique bounded complex-linear extension agrees with pointwise Fourier
restriction on Schwartz functions as an element of `L²(σ)`. -/
def restrictionExtensionType : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (p : ℝ≥0∞) (hp : 1 ≤ p),
    p ≤ ENNReal.ofReal (2 * ((n : ℝ) + 1) / ((n : ℝ) + 3)) →
    letI : Fact (1 ≤ p) := ⟨hp⟩
    ∃! T : Lp ℂ p (volume : Measure (Euclidean n)) →L[ℂ] Lp ℂ 2 (surfaceMeasure n),
      ∀ F : Schwartz n,
        (T (F.toLp p volume) : UnitSphere n → ℂ) =ᵐ[surfaceMeasure n] fourierOnSphere F

end Specs.AN06.Restriction.TomasStein
