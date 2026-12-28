import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.DSubbundles
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SStableNormal

namespace JointTopology.ZeroNormal
open SmoothManifolds ModelData AtlasData BundleData BundleOperationsData
  MetricSplittingData TangentData
noncomputable section
universe u v
set_option maxHeartbeats 1200000

/-- In every induced chart the inverse isomorphism reads the vertical
component of any representative. Thus changing the chart acts on normal
coordinates by the original change of fiber coordinates. -/
def identificationType : Prop :=
  ∀ {m r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : Manifold m a M} {ι : Type v} {E : M → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
    (B : SmoothVectorBundle S r ι E),
    let z : M → Bundle.TotalSpace (Euclidean r) E := fun p => ⟨p, 0⟩
    IsSmoothEmbedding S B.totalManifold z ∧
    Nonempty (NormalBundle S B.totalManifold z) ∧
    ∀ N : NormalBundle S B.totalManifold z,
    letI := N.ambientRealization.space.topology
    letI := N.pullback.space.topology
    letI := N.quotient.topology
    ∃ e : SmoothBundleIso B N.quotient.bundle,
      ∀ (p : M) (i : ι) (hi : p ∈ B.baseSet i)
        (c : ModelChart m a M) (hc : c ∈ S.smoothStructure.val)
        (hp : z p ∈ (bundleChart B.coordinates (B.trivialization i) c).source)
        (w : TangentSpace B.totalManifold (z p)),
        (B.trivialization i ⟨p, (e.equiv p).symm
          (QuotientData.quotientProjection (E := fun x => TangentSpace B.totalManifold (z x)) (fun x => LinearMap.range (N.differential x)) p w)⟩).2 =
        (B.coordinates.linearEquiv.symm
          (N.ambientTangent.fiberCoordinates.equiv (bundleChart B.coordinates (B.trivialization i) c) (B.chart_mem i c hc) (z p) hp w)).2
end
end JointTopology.ZeroNormal
