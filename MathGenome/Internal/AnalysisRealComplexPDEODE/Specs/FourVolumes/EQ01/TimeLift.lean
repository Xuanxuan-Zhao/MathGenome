import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.SpatialTrace
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Triple

open MeasureTheory P201 P201Specs.Trace
namespace FourVolumes.EQ01.TimeLift.Spec
open Time SpatialTrace.Spec
set_option maxRecDepth 8000
set_option maxHeartbeats 1600000

/-- The spatial section acts on representatives and their weak derivatives.
The difference has an H¹₀ representative, embedded in the antidual through L². -/
def Acts {n : ℕ} {Ω : Domain n} {𝕜 : Type} [RCLike 𝕜]
    {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (T : H 𝕜 Ω 1 →L[ℝ] B) (L : B →L[ℝ] H 𝕜 Ω 1) : Prop :=
  ∃ _ : CompleteSpace B, ∀ b : {t : ℝ // 0 < t},
    (∀ g : ℝ → B, MemTimeH1 b g →
      MemTimeH1 b (L ∘ g) ∧ (∀ t, T (L (g t)) = g t) ∧
      ∀ d : ℝ → B, MemLp d 2 (timeMeasure b) → HasTimeDeriv b g d →
        MemLp (L ∘ d) 2 (timeMeasure b) ∧ HasTimeDeriv b (L ∘ g) (L ∘ d)) ∧
    (∀ u v : ℝ → H 𝕜 Ω 1, MemTimeH1 b u → MemTimeH1 b v →
      T ∘ u =ᵐ[timeMeasure b] T ∘ v →
      ∃ w : ℝ → H10 𝕜 Ω, (∀ᵐ t ∂timeMeasure b, (w t).val = u t - v t) ∧
        MemLp w 2 (timeMeasure b) ∧
        MemTimeH1 b (fun t =>
          ((innerSL 𝕜).comp (hZeroUnderlying (𝕜 := 𝕜) Ω)).flip
            (hZeroUnderlying Ω (w t))))

def realTimeLift : Prop :=
  ∀ (m : ℕ) (Ω : Domain (m+1)) (h : IsBoundedLipschitzOpen Ω),
    ∃ (T : H ℝ Ω 1 →L[ℝ] Hhalf Ω h) (L : Hhalf Ω h →L[ℝ] H ℝ Ω 1),
      AgreesWithSmooth T ∧ Function.Surjective T ∧ (∀ g, T (L g) = g) ∧
      T.ker = P201Specs.hZeroSubmodule ℝ Ω ∧ Acts T L

def complexTimeLift : Prop :=
  ∀ (m : ℕ) (Ω : Domain (m+1)) (h : IsBoundedLipschitzOpen Ω),
    ∃ (T : H ℂ Ω 1 →L[ℝ] Data Ω h) (L : Data Ω h →L[ℝ] H ℂ Ω 1),
      Exact T L ∧ Acts T L

end FourVolumes.EQ01.TimeLift.Spec
