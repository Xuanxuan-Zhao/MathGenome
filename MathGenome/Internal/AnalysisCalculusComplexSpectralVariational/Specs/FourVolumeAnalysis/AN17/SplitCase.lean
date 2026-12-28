import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.ConcentrationFunction
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan

open MeasureTheory Filter Metric Topology Set

namespace Specs.FourVolumeAnalysis.AN17

local notation "E" d:max => EuclideanSpace ℝ (Fin d)

def splitCaseType : Prop :=
  ∀ {d : ℕ} (μ : ℕ → Measure (E d)) [∀ j, IsFiniteMeasure (μ j)]
    (m a : ℝ) (Q : ℕ → ℝ), 0 < m → (∀ j, (μ j).real univ = m) →
    (∀ k : ℕ, 0 < k → Tendsto (fun j => concentration (μ j) k) atTop (𝓝 (Q k))) →
    Tendsto Q atTop (𝓝 a) → 0 < a → a < m →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ splitting (fun n => μ (φ n)) m a

/-- Consequences for any witnesses, including those obtained after rescaling. -/
def splitRestrictionsType : Prop :=
  ∀ {d : ℕ} (μ : ℕ → Measure (E d)) [∀ j, IsFiniteMeasure (μ j)]
    (y : ℕ → E d) (r R : ℕ → ℝ),
    (∀ j, r j < R j) → Tendsto (fun j => R j - r j) atTop atTop →
    Tendsto (fun j => (μ j).real (ball (y j) (R j) \ ball (y j) (r j))) atTop (𝓝 0) →
    let I := fun j => (μ j).restrict (ball (y j) (r j))
    let O := fun j => (μ j).restrict (ball (y j) (R j))ᶜ
    (∀ L : ℝ, ∀ᶠ j in atTop, ∀ x ∈ (I j).support, ∀ z ∈ (O j).support, L ≤ dist x z) ∧
    (∀ j, (μ j).toSignedMeasure - ((I j).toSignedMeasure + (O j).toSignedMeasure) =
      ((μ j).restrict (ball (y j) (R j) \ ball (y j) (r j))).toSignedMeasure) ∧
    Tendsto (fun j => ((μ j).toSignedMeasure -
      ((I j).toSignedMeasure + (O j).toSignedMeasure)).totalVariation.real univ) atTop (𝓝 0)

end Specs.FourVolumeAnalysis.AN17
