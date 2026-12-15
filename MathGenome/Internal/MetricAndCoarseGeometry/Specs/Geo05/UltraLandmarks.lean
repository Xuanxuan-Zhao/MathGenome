import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Pointed
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.UltraFilter
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Ultralimit

open Filter
open scoped NNReal

namespace Geo05.UltraLandmarksSpec

open UltraDataSpec UltralimitSpec

universe u

/-- Common finite labels for a level of source nets and the corresponding
cover of the open ball in the ultralimit. Label zero is the origin. -/
def existsUltralimitLandmarks : Prop :=
  ∀ {X : ℕ → Type u} [∀ i, MetricSpace (X i)] {o : ∀ i, X i}
    (ω : Ultrafilter ℕ), FreeUltrafilter ω → Specs.Geo05.UniformLocalCovering X o →
    ∀ n : ℕ, 1 ≤ n →
    letI := ultralimitMetricValue ω X o
    ∃ (k : ℕ) (p : Fin (k + 1) → AdmissibleSequence X o),
      p 0 = admissibleOrigin o ∧
      (∀ j i, dist ((p j).val i) (o i) ≤ (n : ℝ)) ∧
      (∀ i, ∀ x ∈ Metric.closedBall (o i) (n : ℝ),
        ∃ j, dist x ((p j).val i) ≤ (2 : ℝ)⁻¹ ^ n) ∧
      (∀ x ∈ Metric.ball (ultralimitOriginValue ω o) (n : ℝ),
        ∃ j, dist x (ultralimitMkValue ω (p j)) ≤ (2 : ℝ)⁻¹ ^ n)

/-- Closed balls around the distinguished ultralimit point are totally bounded. -/
def totallyBounded_ultralimit_closedBall : Prop :=
  ∀ {X : ℕ → Type u} [∀ i, MetricSpace (X i)] {o : ∀ i, X i}
    (ω : Ultrafilter ℕ), FreeUltrafilter ω → Specs.Geo05.UniformLocalCovering X o →
    ∀ R : ℝ, letI := ultralimitMetricValue ω X o
      TotallyBounded (Metric.closedBall (ultralimitOriginValue ω o) R)

/-- The finite nets may be taken with centers in the closed limit ball. -/
def hasNet_ultralimit_closedBall : Prop :=
  ∀ {X : ℕ → Type u} [∀ i, MetricSpace (X i)] {o : ∀ i, X i}
    (ω : Ultrafilter ℕ), FreeUltrafilter ω → Specs.Geo05.UniformLocalCovering X o →
    ∀ (R : ℝ) (ε : ℝ≥0), 0 < ε →
      letI := ultralimitMetricValue ω X o
      ∃ k : ℕ, Specs.Geo05.HasNet ε (Metric.closedBall (ultralimitOriginValue ω o) R) k

end Geo05.UltraLandmarksSpec
