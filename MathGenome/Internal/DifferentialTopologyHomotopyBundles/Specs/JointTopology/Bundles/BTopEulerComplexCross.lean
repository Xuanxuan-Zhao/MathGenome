import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BTopEuler
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BThomSum

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000
open CategoryTheory P202Specs.LocalOrientation
namespace JointTopology.Characteristic
open BOrientationSpec DiskSpec LinearSignSpec
universe w

/-- With DiskProduct.radial this unfolds to ThomSum.chainIn. -/
def radialFrameChain (r : radial_type) {A : Type} [TopologicalSpace A]
    [AddCommGroup A] [Module ℝ A] {n : ℕ} (b : E n ≃L[ℝ] A) :=
  DiskSpec.push ℤ (LinearSignSpec.induced b)
    (DiskSpec.push ℤ ((r n).choose ≫ intoLocal n) (boxChain ℤ n))

def complexCrossType : Prop :=
  ∀ {X : Type w} [TopologicalSpace X] (V W : VBundle ℂ X),
    0 < V.rank → 0 < W.rank →
    let A := V.underlyingReal
    let B := W.underlyingReal
    let S := A.sum B
    let C := (V.sum W).underlyingReal
    ∃ (e : ∀ x, S.E x ≃L[ℝ] C.E x) (hr : S.rank = C.rank),
      (∀ x (v : V.E x) (w : W.E x), e x (v,w) = (v,w)) ∧
      Continuous (fun p : S.Total => (⟨p.1, e p.1 p.2⟩ : C.Total)) ∧
      ∀ (hV : A.rank = 2 * V.rank) (hW : B.rank = 2 * W.rank)
        (hC : C.rank = 2 * (V.sum W).rank) (x : X)
        (b : Frame A x) (c : Frame B x),
        ComplexFrame V hV x b → ComplexFrame W hW x c →
        ∀ (r : radial_type) (z : BOrientationSpec.H S x),
          Represents ℤ (localPair (S.E x) 0)
            (cross ℤ (radialFrameChain r b) (radialFrameChain r c))
            (ThomSumSpec.crossValue A B x z) →
          ∃ d : Frame C x, ComplexFrame (V.sum W) hC x d ∧
            Oriented ℤ d 1 (ThomClassSpec.homologyMap S C (ContinuousMap.id X) e hr x z)
end JointTopology.Characteristic
