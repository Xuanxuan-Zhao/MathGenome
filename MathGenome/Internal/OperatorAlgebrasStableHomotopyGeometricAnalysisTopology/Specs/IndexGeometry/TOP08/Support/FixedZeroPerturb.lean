import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Bordism

open IndexGeometry.TOP05.BordismSpec Set
open scoped ContDiff
namespace IndexGeometry.TOP08.FixedZeroSpec

def perturb : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {m : ℕ} (U K C : Set E) (P : E → V m →L[ℝ] V m) (s : E → V m)
    (W : Set (E × V m)),
    IsOpen U → IsCompact K → K ⊆ U →
    ContDiffOn ℝ ∞ P U → (∀ x ∈ U, ∀ v, P x (P x v) = P x v) →
    ContinuousOn s U → (∀ x ∈ U, P x (s x) = s x) →
    IsClosed C → C ⊆ K →
    (∃ D, IsOpen D ∧ C ⊆ D ∧ D ⊆ U ∧ ContDiffOn ℝ ∞ s D) →
    (∀ x ∈ C, s x = 0 → range (fderiv ℝ s x) = range (P x)) →
    IsOpen W → (∀ x ∈ K, (x, s x) ∈ W) →
    ∃ (O : Set E) (g : E → V m), IsOpen O ∧ K ⊆ O ∧ O ⊆ U ∧
      ContDiffOn ℝ ∞ g O ∧ (∀ x ∈ O, P x (g x) = g x) ∧
      (∃ D, IsOpen D ∧ C ⊆ D ∧ D ⊆ O ∧ EqOn g s D) ∧
      (∀ x ∈ O, g x = 0 → range (fderiv ℝ g x) = range (P x)) ∧
      ∀ x ∈ O, ∀ t ∈ Icc (0 : ℝ) 1, (x, (1-t) • s x + t • g x) ∈ W

end IndexGeometry.TOP08.FixedZeroSpec
