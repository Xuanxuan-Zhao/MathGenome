import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BWeight

namespace JointTopology.Bundles
open Specs.Geo0702.Core.Principal
universe u v

/-- Countable trivializations with a locally finite partition whose closed
supports lie in the corresponding chart domains (TOP-06, C03). -/
def Expected.countableCharts : Prop :=
  ∀ {G X E : Type u} [Group G] [TopologicalSpace G] [TopologicalSpace X]
    [TopologicalSpace E] (B : PrincipalBundle G X E)
    {ι : Type v} (c : ι → PrincipalChart B.proj B.action)
    (φ : PartitionOfUnity ι X Set.univ),
    φ.IsSubordinate (fun i => (c i).baseSet) →
    ∃ (d : ℕ → PrincipalChart B.proj B.action) (ρ : PartitionOfUnity ℕ X Set.univ),
      ρ.IsSubordinate (fun n => (d n).baseSet)
end JointTopology.Bundles
