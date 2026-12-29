import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Distributions
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

noncomputable section
open MeasureTheory TopologicalSpace Filter
open scoped Topology ContDiff
namespace FourVolumes.AN05.Expected

def positiveMeasure : Prop :=
  ∀ {n : ℕ} {U : Opens (Cn n)} (T : ScalarDistribution U ℝ),
    (∀ φ : SmoothTest U ℝ, (∀ x, 0 ≤ φ x) → 0 ≤ T φ) →
    ∃ μ : Measure U, μ.Regular ∧ IsLocallyFiniteMeasure μ ∧
      ∀ φ : SmoothTest U ℝ, (∫ x : U, φ x ∂μ) = T φ

/-- Pairings on ambient functions are only used on tests supported inside U.
The local variation bound is expressed in dual form on differences of tests.
E can be the space of coefficients of test forms. -/
def weakContinuousTests : Prop :=
  ∀ {n : ℕ} {U : Opens (Cn n)} {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {Y : Type} [PseudoMetricSpace Y]
    {ι : Type} {l : Filter ι} (A : ι → (Cn n → E) → Y) (B : (Cn n → E) → Y),
    (∀ K : Set (Cn n), IsCompact K → K ⊆ U →
      ∃ C : ℝ, 0 < C ∧ ∀ f g : Cn n → E, Continuous f → Continuous g →
        tsupport f ⊆ K → tsupport g ⊆ K → ∀ δ : ℝ, 0 < δ →
        (∀ x, dist (f x) (g x) ≤ δ) →
        (∀ᶠ i in l, dist (A i f) (A i g) ≤ C * δ) ∧ dist (B f) (B g) ≤ C * δ) →
    (∀ φ : Cn n → E, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      Tendsto (fun i => A i φ) l (𝓝 (B φ))) →
    ∀ f : Cn n → E, Continuous f → HasCompactSupport f → tsupport f ⊆ U →
      Tendsto (fun i => A i f) l (𝓝 (B f))

end FourVolumes.AN05.Expected
