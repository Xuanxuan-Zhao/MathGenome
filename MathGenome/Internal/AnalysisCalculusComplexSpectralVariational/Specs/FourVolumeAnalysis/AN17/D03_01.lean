import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.SplitCase

open MeasureTheory Filter Metric Topology Set

namespace Specs.FourVolumeAnalysis.AN17

local notation "E" d:max => EuclideanSpace ℝ (Fin d)

/-- The support and variation conclusions refer to the same balls as the mass limits. -/
def fullSplit {d : ℕ} (μ : ℕ → Measure (E d)) [∀ j, IsFiniteMeasure (μ j)]
    (m a : ℝ) : Prop :=
  ∃ (y : ℕ → E d) (r R : ℕ → ℝ),
    (∀ j, 0 < r j ∧ r j < R j) ∧
    Tendsto r atTop atTop ∧ Tendsto (fun j => R j - r j) atTop atTop ∧
    Tendsto (fun j => (μ j).real (ball (y j) (r j))) atTop (𝓝 a) ∧
    Tendsto (fun j => (μ j).real (ball (y j) (R j) \ ball (y j) (r j))) atTop (𝓝 0) ∧
    Tendsto (fun j => (μ j).real (ball (y j) (R j))ᶜ) atTop (𝓝 (m - a)) ∧
    let I := fun j => (μ j).restrict (ball (y j) (r j))
    let O := fun j => (μ j).restrict (ball (y j) (R j))ᶜ
    (∀ L : ℝ, ∀ᶠ j in atTop, ∀ x ∈ (I j).support, ∀ z ∈ (O j).support, L ≤ dist x z) ∧
    Tendsto (fun j => ((μ j).toSignedMeasure -
      ((I j).toSignedMeasure + (O j).toSignedMeasure)).totalVariation.real univ) atTop (𝓝 0)

def alternatives {d : ℕ} (μ : ℕ → Measure (E d)) [∀ j, IsFiniteMeasure (μ j)]
    (m : ℝ) : Prop :=
  ∃ (φ : ℕ → ℕ) (Q : ℕ → ℝ) (a : ℝ), StrictMono φ ∧
    (∀ k : ℕ, 0 < k → Tendsto (fun j => concentration (μ (φ j)) k) atTop (𝓝 (Q k))) ∧
    Tendsto Q atTop (𝓝 a) ∧ 0 ≤ a ∧ a ≤ m ∧
    (a = m → tight (fun j => μ (φ j)) m) ∧
    (a = 0 → ∀ r : ℝ, 0 < r → Tendsto (fun j => concentration (μ (φ j)) r) atTop (𝓝 0)) ∧
    (0 < a → a < m → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ fullSplit (fun j => μ (φ (ψ j))) m a)

def concentrationTrichotomyType : Prop :=
  ∀ {d : ℕ} (μ : ℕ → Measure (E d)) [∀ j, IsFiniteMeasure (μ j)]
    (m : ℝ), 0 < m → (∀ j, (μ j).real univ = m) → alternatives μ m

def concentrationTrichotomyLimitType : Prop :=
  ∀ {d : ℕ} (μ : ℕ → Measure (E d)) [∀ j, IsFiniteMeasure (μ j)]
    (m : ℝ), 0 < m → Tendsto (fun j => (μ j).real univ) atTop (𝓝 m) → alternatives μ m

end Specs.FourVolumeAnalysis.AN17
