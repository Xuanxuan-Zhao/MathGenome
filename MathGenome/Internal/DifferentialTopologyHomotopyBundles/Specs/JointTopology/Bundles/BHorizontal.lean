import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BGauge
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BMaurer

namespace JointTopology.Bundles.Horizontal
open SmoothManifolds.DistributionData FormData Specs.Geo0702.Core.Principal
open Specs.Geo0702.Euler.ExteriorCalculus
universe u

def involutiveType : Prop :=
  ∀ {n d : ℕ} {M G P : Type u} [TopologicalSpace M] [TopologicalSpace G] [Group G]
    [TopologicalSpace P] {S : Manifold n .euclidean M} {L : Manifold d .euclidean G}
    {H : LieStructure L} (B : SmoothPrincipalBundle S L H P) (ω : Connection B),
    GaugeData.IsFlat B ω →
    ∃ D : SmoothDistribution (cotangentValue B.totalManifold) n,
      D.fiber = horizontal B ω ∧ IsInvolutive D

def sectionType : Prop :=
  ∀ {n d : ℕ} {M G P : Type u} [TopologicalSpace M] [TopologicalSpace G] [Group G]
    [TopologicalSpace P] {S : Manifold n .euclidean M} {L : Manifold d .euclidean G}
    {H : LieStructure L} (B : SmoothPrincipalBundle S L H P) (ω : Connection B),
    GaugeData.IsFlat B ω → ∀ p : P,
    ∃ (U : Set M) (hU : IsOpen U) (hp : B.proj p ∈ U) (s : LocalSection B U hU),
      s.toFun ⟨B.proj p, hp⟩ = p ∧ localForm B ω s = 0

end JointTopology.Bundles.Horizontal
