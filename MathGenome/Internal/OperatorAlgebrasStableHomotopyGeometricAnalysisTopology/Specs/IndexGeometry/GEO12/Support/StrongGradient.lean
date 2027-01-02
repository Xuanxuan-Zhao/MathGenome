import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.SupportDistribution
import Mathlib.Topology.Instances.Matrix

open MeasureTheory Filter Set
open scoped Topology NNReal
namespace Specs.IndexGeometry.GEO12.StrongGradient
open _root_.IndexGeometry.GEO12.SupportDistribution

/-- Local strong convergence of spatial differentials in the limiting metric.
Only C⁰ convergence of the regular metrics is needed. The bound on each compact
set is distributional with the compactly supported Lipschitz tests of D04.A01. -/
def strong : Prop :=
  ∀ {m n : ℕ} (U : Set (Domain m n)) (G : ℕ → MetricField m n) (g : MetricField m n)
    (F : ℕ → Domain m n → ℝ) (f : Domain m n → ℝ),
    Regular U g → (∀ k, Regular U (G k)) →
    (∀ K, IsCompact K → K ⊆ U → ∀ i j, TendstoUniformlyOn (fun k z => G k z i j) (fun z => g z i j) atTop K) →
    (∀ K, IsCompact K → K ⊆ U → TendstoUniformlyOn F f atTop K) →
    (∀ K, IsCompact K → K ⊆ U → ∃ L : ℝ≥0, ∀ k, LipschitzOnWith L (F k) K) →
    (∀ K, IsCompact K → K ⊆ U → ∃ C : ℝ, ∀ k φ, test U φ → tsupport φ ⊆ K →
      (∀ z ∈ U, 0 ≤ φ z) →
      (∫ z in U, -pairing (G k) (F k) φ z * density (G k) z) ≤
        ∫ z in U, C * φ z * density (G k) z) →
    ∀ K, IsCompact K → K ⊆ U →
      Tendsto (fun k => ∫ z in K, pairing g (F k - f) (F k - f) z * density g z)
        atTop (𝓝 0)
end Specs.IndexGeometry.GEO12.StrongGradient
