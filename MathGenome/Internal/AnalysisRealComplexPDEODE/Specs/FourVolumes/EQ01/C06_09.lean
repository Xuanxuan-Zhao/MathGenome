import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Translations
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Primitive

open MeasureTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace FourVolumes.EQ01.Endpoint
open Time Translation

def shiftSize (T : {t : ℝ // 0 < t}) (p : ℝ≥0∞)
    {Y : Type*} [NormedAddCommGroup Y] (u : ℝ → Y) (h : ℝ) :=
  eLpNorm (translationDifference u h) p (volume.restrict (translationInterval T h))

/-- A continuous linear map can in particular be the composite of the two inclusions.
No uniform spatial bound is needed for these estimates. -/
def bounds : Prop :=
  ∀ (T : {t : ℝ // 0 < t}) {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (J : X →L[ℝ] Y) (p r : ℝ≥0∞), 1 ≤ p →
    ((p ≠ ∞ ∧ r = 1) ∨ (p = ∞ ∧ 1 < r)) →
    let a := if p = ∞ then 1 - 1 / r.toReal else 1 / p.toReal
    (∀ (u : ℝ → X) (g : ℝ → Y), MemLp u p (timeMeasure T) →
      MemLp g r (timeMeasure T) → HasTimeDeriv T (J ∘ u) g →
      ∀ h ∈ Ioo (0 : ℝ) T.val, shiftSize T p (J ∘ u) h ≤
        ENNReal.ofReal h ^ a * eLpNorm g r (timeMeasure T)) ∧
    ∀ (F : Set (ℝ → X)) (M : ℝ≥0∞), M ≠ ∞ →
      (∀ u ∈ F, MemLp u p (timeMeasure T) ∧ ∃ g, MemLp g r (timeMeasure T) ∧
        HasTimeDeriv T (J ∘ u) g ∧ eLpNorm g r (timeMeasure T) ≤ M) →
      Tendsto (fun h => ⨆ u ∈ F, shiftSize T p (J ∘ u) h) (𝓝[>] 0) (𝓝 0)

def ramp (n : ℕ) (t : ℝ) := min 1 (n * t)

def failure : Prop :=
  ∀ T : {t : ℝ // 0 < t},
    (∀ n : ℕ, MemLp (ramp n) ∞ (timeMeasure T) ∧
      eLpNorm (ramp n) ∞ (timeMeasure T) ≤ 1 ∧
      ∃ g, HasTimeDeriv T (ramp n) g ∧ MemLp g 1 (timeMeasure T) ∧
        eLpNorm g 1 (timeMeasure T) ≤ 1) ∧
    ¬ Tendsto (fun h => ⨆ n : ℕ, shiftSize T ∞ (ramp n) h) (𝓝[>] 0) (𝓝 0)

end FourVolumes.EQ01.Endpoint
