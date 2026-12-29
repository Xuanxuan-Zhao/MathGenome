import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.TopologicalFlow
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.OmegaTopology

open Set Filter Topology D13Unified
namespace FourVolumes.EQ02
universe u

/-- Time zero is the start of the forward trajectory. Any past part of
the representative is immaterial to maximality and compact confinement. -/
def precompactOrbitSpec : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (F : AutonomousODE E), TwoSidedLocalUniqueness F.toODE.domain F.toODE.eval →
    ∀ (I : Set ℝ) (x : ℝ → E), ClassicalSolution F.toODE.domain F.toODE.eval I x →
    0 ∈ I →
    (∀ J y, ClassicalSolution F.toODE.domain F.toODE.eval J y →
      ExtendsCurve I x J y → J ∩ Ici 0 ⊆ I) →
    IsCompact (closure (x '' (I ∩ Ici 0))) →
    closure (x '' (I ∩ Ici 0)) ⊆ F.domain →
    Ici 0 ⊆ I ∧ (orbitOmega x).Nonempty ∧ IsCompact (orbitOmega x) ∧
    IsConnected (orbitOmega x) ∧
    (∀ p, p ∈ orbitOmega x ↔ ∃ t : ℕ → ℝ, (∀ n, 0 ≤ t n) ∧
      Tendsto t atTop atTop ∧ Tendsto (x ∘ t) atTop (𝓝 p)) ∧
    (∀ p ∈ orbitOmega x, ∃ y : ℝ → E,
      ClassicalIVP F.toODE.domain F.toODE.eval univ y 0 p ∧ range y ⊆ orbitOmega x) ∧
    Tendsto (fun t => Metric.infDist (x t) (orbitOmega x)) atTop (𝓝 0)

end FourVolumes.EQ02
