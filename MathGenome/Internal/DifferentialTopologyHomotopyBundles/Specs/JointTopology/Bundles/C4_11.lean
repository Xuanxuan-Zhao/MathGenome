import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BJoint
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BBockstein

noncomputable section
namespace JointTopology.Bundles.C4_11
open Geo0702 Geo0702.SpinCoverSpec Geo0702.SpinCSpec Geo0702.Bockstein.Spec
open Specs.Geo0702.Core.Principal P202.Cellular P202Specs.CupProduct Characteristic Marked
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false

abbrev frameMap {n : ℕ} (hn : 2 ≤ n) (e : SpinActionSpec.SO n ≃* MatrixGroup.SO n) :=
  (MonoidHom.fst _ _).comp (matrixJoint hn e)

/-- The determinant line is presented by unitary frames on the extension
of the source principal bundle by the determinant character. -/
def DetLine {n : ℕ} {hn : 2 ≤ n} {e : SpinActionSpec.SO n ≃* MatrixGroup.SO n}
    {X P : Type} [TopologicalSpace X] [TopologicalSpace P]
    {B : PrincipalBundle (MatrixGroup.SO n) X P}
    (Q : Lift (frameMap hn e) B) (W : VBundle ℂ X) : Prop :=
  ∃ (D : Change.Extension Q.source.bundle (determinant n)) (l : W.Metric),
    Nonempty (BJoint.LineFrames D.bundle W l)

def spinCType : Prop :=
  ∀ (μ : NaturalCohomologyRing.{0,0} ℤ) (ν : NaturalCohomologyRing.{0,0} (ZMod 2))
    (n : ℕ) (hn : 2 ≤ n) (e : SpinActionSpec.SO n ≃* MatrixGroup.SO n), IsFrameEquiv e →
    ∀ {X P : Type} [TopologicalSpace X] [CWStructure X] [TopologicalSpace P]
      (B : PrincipalBundle (MatrixGroup.SO n) X P) (V : VBundle ℝ X) (m : V.Metric),
      C4_10.PositiveFrames B V m →
      (Nonempty (Lift (frameMap hn e) B) ↔ beta (TopCat.of X) (sw ν V 2) = 0) ∧
      (Nonempty (Lift (frameMap hn e) B) ↔
        ∃ d : LineClass.H ℤ 2 X, rho₂ (TopCat.of X) d = sw ν V 2) ∧
      (Nonempty (Lift (frameMap hn e) B) →
        ∃ _ : AddAction (LineClass.H ℤ 2 X) (LiftClasses (frameMap hn e) B),
          IsAddTorsor (LineClass.H ℤ 2 X) (LiftClasses (frameMap hn e) B)) ∧
      (∀ Q : Lift (frameMap hn e) B, (∃ W, DetLine Q W) ∧
        ∀ W, DetLine Q W → rho₂ (TopCat.of X) (chern μ W 1) = sw ν V 2) ∧
      ∀ d : LineClass.H ℤ 2 X, rho₂ (TopCat.of X) d = sw ν V 2 →
        ∃ (Q : Lift (frameMap hn e) B) (W : VBundle ℂ X), DetLine Q W ∧ chern μ W 1 = d

end JointTopology.Bundles.C4_11
