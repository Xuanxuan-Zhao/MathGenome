import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BSmoothPrincipal
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C1_2

noncomputable section
namespace JointTopology.Bundles.FrameGram
open SmoothManifolds.ModelData SmoothManifolds.BundleData Frames FrameEquivalence
open Specs.Geo0702.Core.Principal

def statement : Prop :=
  ∀ {n r : ℕ} {X K : Type} [TopologicalSpace X] [RCLike K]
    (S : Manifold n .euclidean X) (U : Set X), IsOpen U →
    ∀ h : X → Std K r → Std K r → K,
    (∀ x ∈ U, ∀ v w, star (h x v w) = h x w v) →
    (∀ x ∈ U, ∀ u v w, h x u (v + w) = h x u v + h x u w) →
    (∀ x ∈ U, ∀ u c v, h x u (c • v) = c * h x u v) →
    (∀ x ∈ U, ∀ v, v ≠ 0 → 0 < RCLike.re (h x v v)) →
    (∀ v w, SmoothOnBase S (fun x => h x v w) U) →
    ∃ a : X → GeneralLinear K r,
      (∀ x ∈ U, ∀ v w, h x (a x v) (a x w) = pairing v w) ∧
      ∀ v, SmoothOnBase S (fun x => a x v) U

end JointTopology.Bundles.FrameGram
