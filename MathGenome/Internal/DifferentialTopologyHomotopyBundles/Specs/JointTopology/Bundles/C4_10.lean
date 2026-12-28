import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C4_8
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BTwist
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C1_12
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C2_15

noncomputable section
namespace JointTopology.Bundles.C4_10
open P202.Cellular P202Specs.CupProduct JointTopology.Characteristic
open Geo0702 Geo0702.SpinCoverSpec Specs.Geo0702.Core.Principal Frames Marked
set_option maxHeartbeats 1500000

/-- An orientation presented by its principal bundle of positive orthonormal
frames. Evaluation uses the same column coordinates as the spin covering. -/
structure PositiveFrames {r : ℕ} {X P : Type} [TopologicalSpace X] [TopologicalSpace P]
    (B : PrincipalBundle (MatrixGroup.SO r) X P) (V : VBundle ℝ X) (m : V.Metric) where
  rank : V.rank = r
  ev : P → Std ℝ r → V.Total
  cont : Continuous (Function.uncurry ev)
  act : ∀ p g v, ev (B.action.act p g) v = ev p (g.val.mulVec v)
  linear : ∀ x p, B.proj p = x → ∃ a : Std ℝ r ≃ₗ[ℝ] V.E x,
    (∀ v, ev p v = ⟨x,a v⟩) ∧ ∀ v w, m.inner x (a v) (a w) = pairing v w

abbrev HOne (X : Type) [TopologicalSpace X] := LineClass.H (ZMod 2) 1 X

def spinType : Prop :=
  ∀ (ν : NaturalCohomologyRing.{0,0} (ZMod 2)) (r : ℕ) (hr : 2 ≤ r)
    (e : SpinActionSpec.SO r ≃* MatrixGroup.SO r), IsFrameEquiv e →
    ∀ {X P : Type} [TopologicalSpace X] [CWStructure X] [TopologicalSpace P]
      (B : PrincipalBundle (MatrixGroup.SO r) X P) (V : VBundle ℝ X) (m : V.Metric),
      PositiveFrames B V m →
      (Nonempty (Lift (frameCover hr e) B) ↔ sw ν V 2 = 0) ∧
      (Nonempty (Lift (frameCover hr e) B) →
        ∃ _ : AddAction (HOne X) (LiftClasses (frameCover hr e) B),
          IsAddTorsor (HOne X) (LiftClasses (frameCover hr e) B))

end JointTopology.Bundles.C4_10
