import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.C6_6

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
namespace JointTopology.AngularOrientation
open Incidence
open CategoryTheory HomologicalComplex Topology Set HandleData SurgeryData LayerData DiskCopies DiskSpec
open Surgery.SDeckAction.Spec Surgery.SDeckHomology.Spec
open P202Specs.RelativeSingularChains P202Specs.SpheresDisks P202Specs.LocalOrientation
open P202Specs.ChainLES P202Specs.CompactOrientation LocalDegree ChartSignSpec
open P202Specs.RelativeFundamentalClass.Triple
def statement : Prop :=
  ∃ (w : H (diskPair 2) 2) (o : H (punctured 1) 1),
    IsGenerator ℤ w ∧ IsGenerator ℤ o ∧
    ∀ e : DegreewiseShortExact (sequence HandleBoundary.K (diskPair 2)),
    let v := absoluteToSupported ℤ (Surface 1) 1 (connecting e 2 1 (by simp) w)
    ∀ (x : Surface 1) (α : Chart 1 x),
    (∃ θ : ℝ, ∀ᶠ z : E 1 in 𝓝 0,
      (α.e z).val.val = !₂[Real.cos (θ + z 0), Real.sin (θ + z 0)]) →
    ∀ s t : ℤˣ, Signed ℤ (BeltCount.standard 1) t o →
      Signed ℤ α s (restrictPoint ℤ (mem_univ x) 1 v) → s.val * t.val = 1
end JointTopology.AngularOrientation
