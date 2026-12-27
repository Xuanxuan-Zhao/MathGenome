import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.TVS
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.UniformSpace.CompactConvergence

open Filter Topology ExpandedFA.P1
namespace JointAnalysis.AN07.C03_04Spec

def CompactOpen.{u,v} : Prop :=
  ∀ (𝕜 : Type u) [RCLike 𝕜],
    (∃ p : ℕ → Seminorm 𝕜 C(ℝ, 𝕜),
      (∀ n f, p n f = ⨆ t : Metric.closedBall (0 : ℝ) (n : ℝ), ‖f t‖) ∧
      WithSeminorms p) ∧
    FrechetSpace 𝕜 C(ℝ, 𝕜) ∧
    (∀ {ι : Type v} (l : Filter ι) (F : ι → C(ℝ, 𝕜)) (f : C(ℝ, 𝕜)),
      Tendsto F l (𝓝 f) ↔ ∀ K, IsCompact K → TendstoUniformlyOn (fun i t => F i t) f l K) ∧
    ¬ ∃ q : Seminorm 𝕜 C(ℝ, 𝕜), (∀ f, q f = 0 ↔ f = 0) ∧
      WithSeminorms (fun _ : Unit => q)

end JointAnalysis.AN07.C03_04Spec
