import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Spatial
import MathGenome.LinearPDE.Topics.P201.Potential

open Set MeasureTheory Filter
open scoped Topology
namespace FourVolumes.EQ01.C04_04.Spec
open P201Specs P201Specs.GreenConstruction

/-- EQ01-C04-04. FullStatement includes the signed interval formula, the
component interval kernel, symmetry, component signs, and Represents for
all C² data on the closure (within derivatives). Represents identifies the
collar pairing with the physical surface integral on the original boundary.

The additional uniqueness assertion applies to every row of any such
kernel. The competitor needs only local integrability, the distributional
equation and zero limits from inside the domain. -/
def DirichletGreenStatement : Prop :=
  GreenRepresentation.FullStatement ∧
  ∀ {n : ℕ}, 1 ≤ n → ∀ (Ω : Domain n), Bornology.IsBounded (Ω : Set (Space n)) →
    ∀ x ∈ Ω, ∀ g : Space n → ℝ, IsGreenFunction Ω x g →
    ∀ v : Space n → ℝ, LocallyIntegrableOn v (Ω : Set _) volume →
      -distributionLaplacian (regularDistribution Ω v) = poleDirac Ω x →
      (∀ z ∈ frontier (Ω : Set _), Tendsto v (𝓝[↑Ω] z) (𝓝 0)) →
      regularDistribution Ω v = regularDistribution Ω g ∧
        (ContinuousOn v (punctured Ω x) → EqOn v g (punctured Ω x))

end FourVolumes.EQ01.C04_04.Spec
