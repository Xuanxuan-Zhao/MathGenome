import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.SpinCover
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

noncomputable section
namespace JointTopology.Bundles.BSpin
open Geo0702 Geo0702.CliffordSpec Geo0702.SpinCoverSpec

def spinType : Prop :=
  FrameIdentification ∧ CircleDoubleCover ∧ SmoothDoubleCover ∧
  ∀ (n : ℕ) (hn : 2 ≤ n) (e : SpinActionSpec.SO n ≃* MatrixGroup.SO n),
    IsFrameEquiv e →
    let p := frameCover hn e
    IsCoveringMap p ∧ Function.Surjective p ∧ Nat.card p.ker = 2 ∧
    (∀ s, p s = 1 ↔ spinVal s = 1 ∨ spinVal s = -1) ∧
    (∀ s ∈ p.ker, ∀ t, Commute s t) ∧
    (3 ≤ n → SimplyConnectedSpace (SpinGroup n))

end JointTopology.Bundles.BSpin
