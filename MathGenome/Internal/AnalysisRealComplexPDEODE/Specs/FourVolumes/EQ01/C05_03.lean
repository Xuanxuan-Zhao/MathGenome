import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Directional
import MathGenome.Internal.LinearPDE.P201Specs.Elliptic.InteriorH2

noncomputable section
open MeasureTheory
open scoped NNReal
namespace FourVolumes.EQ01.C05_03.Spec
open FourVolumes.EQ01.Spatial.Spec
open P201Specs.InteriorH2

def criterion : Prop := Directional.Spec.localCriterion

/-- The lower orders are moved to the right in the distributional equation. -/
def LocalEquation {n : ℕ} (Ω : Domain n) (A : Space n → Space n →L[ℝ] Space n)
    (b : Space n → Space n) (c u f : Space n → ℝ) : Prop :=
  ∀ V, CompactlyContained V Ω → ∀ v : H ℝ V 1,
    u =ᵐ[domainMeasure V] P201.hUnderlying V 1 v →
    WeakEquation V A v (fun x => f x - inner ℝ (b x) (P201.hGradient v x) - c x * u x)

/-- V is the larger comparison domain U'. Only bounds on V are needed. -/
def estimate : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ (Ω V U : Domain n),
    CompactlyContained U V → CompactlyContained V Ω →
    ∀ A : Space n → Space n →L[ℝ] Space n,
    LocallyLipschitzOn (Ω : Set (Space n)) A → LocallyUniformlyElliptic Ω A →
    ∀ B : ℝ≥0, ∃ C : ℝ, 0 < C ∧
    ∀ (b : Space n → Space n) (c u f : Space n → ℝ),
    AEStronglyMeasurable b (domainMeasure V) →
    AEStronglyMeasurable c (domainMeasure V) →
    (∀ᵐ x ∂domainMeasure V, ‖b x‖ ≤ B) →
    (∀ᵐ x ∂domainMeasure V, |c x| ≤ B) →
    MemHLoc Ω 1 u → (∀ W, CompactlyContained W Ω → MemLp f 2 (domainMeasure W)) →
    LocalEquation Ω A b c u f →
    ∃ (v : H ℝ V 1) (w : H ℝ U 2),
      u =ᵐ[domainMeasure V] P201.hUnderlying V 1 v ∧
      u =ᵐ[domainMeasure U] P201.hUnderlying U 2 w ∧
      ‖w‖ ≤ C * (‖v‖ + (eLpNorm f 2 (domainMeasure V)).toReal)

end FourVolumes.EQ01.C05_03.Spec
