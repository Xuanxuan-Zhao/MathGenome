import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BSmoothFrames

namespace JointTopology.Bundles.FrameSumIsomorphism
open SmoothManifolds.ModelData SmoothManifolds.BundleData Frames FrameEquivalence SmoothFrames

def statement : Prop :=
  ∀ {K : Type} [RCLike K] {n : ℕ} {X : Type} [TopologicalSpace X]
    {S : Manifold n .euclidean X} {V R W : VBundle K X}
    (A : Lift S V) (F : Lift S R) (D : Lift S W) (U : Lift S (V.sum R)),
    SumLift A F U →
    ∀ (i : ∀ x, V.E x →ₗ[K] W.E x) (j : ∀ x, R.E x →ₗ[K] W.E x),
      Carries A D (fun z => ⟨z.1,i z.1 z.2⟩) →
      Carries F D (fun z => ⟨z.1,j z.1 z.2⟩) →
      (∀ x, Function.Bijective (fun q : V.E x × R.E x => i x q.1 + j x q.2)) →
      ∃ e : (V.sum R).Iso W,
        Carries U D (fun z => ⟨z.1,e.equiv z.1 z.2⟩) ∧
        Carries D U (fun z => ⟨z.1,(e.equiv z.1).symm z.2⟩) ∧
        ∀ x v w, e.equiv x (v,w) = i x v + j x w

end JointTopology.Bundles.FrameSumIsomorphism
