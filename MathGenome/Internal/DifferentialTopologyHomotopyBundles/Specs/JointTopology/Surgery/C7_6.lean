import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SNormalSplit
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SZeroNormal
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Examples.SpheresAndTori

namespace JointTopology.SphereNormal
open SmoothManifolds ModelData AtlasData BundleData BundleOperationsData
  MetricSplittingData TangentData TangentBundleData SphereTorusData
noncomputable section
set_option maxHeartbeats 1200000

def zeroType : Prop :=
  ∀ {n : ℕ} {S : Manifold n .euclidean (Sphere n)}
    {U : TangentBundleStructure S} (R : TangentRealization U),
    letI := R.space.topology
    let B := R.space.bundle
    let z : Sphere n → Bundle.TotalSpace (Euclidean n) (TangentSpace S) := fun p => ⟨p, 0⟩
    IsSmoothEmbedding S B.totalManifold z ∧
    Nonempty (NormalBundle S B.totalManifold z) ∧
    ∀ N : NormalBundle S B.totalManifold z,
    letI := N.ambientRealization.space.topology
    letI := N.pullback.space.topology
    letI := N.quotient.topology
    ∃ e : SmoothBundleIso B N.quotient.bundle,
      ∀ (p : Sphere n) (i : TangentIndex S) (hi : p ∈ B.baseSet i)
        (c : ModelChart n .euclidean (Sphere n)) (hc : c ∈ S.smoothStructure.val)
        (hp : z p ∈ (bundleChart B.coordinates (B.trivialization i) c).source)
        (w : TangentSpace B.totalManifold (z p)),
        (B.trivialization i ⟨p, (e.equiv p).symm
          (QuotientData.quotientProjection (E := fun x => TangentSpace B.totalManifold (z x)) (fun x => LinearMap.range (N.differential x)) p w)⟩).2 =
        (B.coordinates.linearEquiv.symm
          (N.ambientTangent.fiberCoordinates.equiv (bundleChart B.coordinates (B.trivialization i) c) (B.chart_mem i c hc) (z p) hp w)).2

/-- The two smooth isomorphisms use exactly the same outward radial field. -/
def sphereType : Prop :=
  ∀ {n : ℕ} (S : Manifold n .euclidean (Sphere n))
    (T : Manifold (n+1) .euclidean (Euclidean (n+1))),
    S.smoothStructure.val = maximalExtension (⊤ : ℕ∞) (hemisphereAtlas n) →
    T.smoothStructure.val = maximalExtension (⊤ : ℕ∞) {fiberChart (n+1)} →
    IsSmoothEmbedding S T Subtype.val ∧
    Nonempty (NormalBundle S T Subtype.val) ∧
    ∃ hc : fiberChart (n+1) ∈ T.smoothStructure.val,
    ∀ N : NormalBundle S T Subtype.val,
    letI := N.sourceRealization.space.topology
    letI := N.ambientRealization.space.topology
    letI := N.pullback.space.topology
    letI := N.quotient.topology
    ∃ (D : StableNormalDefs.TrivialBundle S 1)
      (W : StableNormalDefs.TrivialBundle S (n+1)),
    letI := D.val.topology
    letI := W.val.topology
    ∃ (f : BundleDefs.Isomorphism D.val.bundle N.quotient.bundle)
      (V : DirectSumBundle N.sourceRealization.space.bundle D.val.bundle),
    letI := V.space.topology
    ∃ e : BundleDefs.Isomorphism V.space.bundle W.val.bundle,
    ∀ (p : Sphere n) (t : Euclidean 1),
      let C := N.ambientTangent.fiberCoordinates.equiv (fiberChart (n+1)) hc p.val (Set.mem_univ _)
      f.val p t = (N.differential p).range.mkQ (C.symm (t 0 • p.val)) ∧
      ∀ v, e.val p (v,t) = C (N.differential p v) + t 0 • p.val
end
end JointTopology.SphereNormal
