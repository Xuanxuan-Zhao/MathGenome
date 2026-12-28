import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HChangeStep
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C3_13

noncomputable section
universe u v
open P202.Cellular P202Specs.Topology Function
namespace JointTopology.Homotopy.HChangeLimit.Spec
open HPi.Spec HLocalData.Spec HStageData.Spec HTrunc.Spec
set_option backward.isDefEq.respectTransparency false

/-- Tower index j represents degree j+1. The comparison into the limit
gives the strictly compatible family by projection. -/
def change : Prop :=
  ∀ (B : Type v) [CommRing B] {X : Type u} [TopologicalSpace X]
    [CWStructure X] [SimplyConnectedSpace X] (x : X) (hx : x ∈ skeleton X 0)
    (D : ℕ → Type u) [∀ r, AddCommGroup (D r)]
    (φ : ∀ r, additivePi (r+1) X x →+ D r), stageHypotheses B x hx D φ →
  ∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : CWStructure Y)
    (y : Y) (f : PointedMap X Y x y),
    y ∈ skeleton Y 0 ∧ SimplyConnectedSpace Y ∧ homologyEquivalence B f ∧
    (∀ r, ∃ e : positivePi (r+1) Y y ≃* Multiplicative (D r),
      ∀ a, (e (induced (r+1) f a)).toAdd = φ r (Additive.ofMul a)) ∧
    ∃ (T : C3_13.Spec.Tower.{u}) (h : PointedMap X T.Limit x T.base)
      (p : PointedMap Y T.Limit y T.base),
      cwApproximation p ∧ h.map.HomotopicRel (p.map.comp f.map) {x} ∧
      Subsingleton (T.E 0) ∧
      ∀ j, Truncated (T.x j) (j+1) ∧
        (∀ a, (T.p j).map ((T.proj (j+1)).map (h.map a)) = (T.proj j).map (h.map a)) ∧
        ∀ i, i ≤ j → Bijective (induced i ((T.proj j).comp p))

end JointTopology.Homotopy.HChangeLimit.Spec
