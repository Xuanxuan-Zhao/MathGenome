import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BSmoothFrames

namespace JointTopology.Bundles.FrameOrthogonalCharts
open SmoothManifolds.ModelData SmoothManifolds.BundleData Frames FrameEquivalence SmoothFrames

def statement : Prop :=
  ∀ {K : Type} [RCLike K] {n : ℕ} {X : Type} [TopologicalSpace X]
    {S : Manifold n .euclidean X} {V W : VBundle K X} (A : Lift S V) (D : Lift S W)
    (m : W.Metric), Regular D (some m) →
    (∀ {t : ℕ} {Y : Type} [TopologicalSpace Y] (T : Manifold t .euclidean Y)
      (p : Y → X) (u v : ∀ y, W.E (p y)),
      Plot D T (fun y => ⟨p y,u y⟩) → Plot D T (fun y => ⟨p y,v y⟩) →
      SmoothOnBase T (fun y => m.inner (p y) (u y) (v y)) Set.univ) →
    ∀ (i : V.MapOver W (ContinuousMap.id X)), (∀ x, Function.Injective (i.linear x)) →
      Carries A D (fun z => ⟨z.1,i.linear z.1 z.2⟩) →
    ∃ (k : ℕ) (N : ∀ x, Submodule K (W.E x)),
      (∀ x, Function.Bijective (fun q : V.E x × ↥(N x) => (show W.E x from i.linear x q.1) + q.2.val)) ∧
      (∀ x v (w : N x), m.inner x (i.linear x v) w.val = 0) ∧
      (∀ x : X, ∃ (U : Set X) (_ho : IsOpen U), x ∈ U ∧
        ∃ a : ∀ z : U, Std K k ≃ₗ[K] ↥(N z.val),
        ∀ {t : ℕ} {Y : Type} [TopologicalSpace Y] (T : Manifold t .euclidean Y)
          (p : Y → U), IsSmooth T S (fun y => (p y).val) →
          ∀ v : Y → Std K k, SmoothOnBase T v Set.univ ↔
            Plot D T (fun y => ⟨(p y).val,(a (p y) (v y)).val⟩))

end JointTopology.Bundles.FrameOrthogonalCharts
