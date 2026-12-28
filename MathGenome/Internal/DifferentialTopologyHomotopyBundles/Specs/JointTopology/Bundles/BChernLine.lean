import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C5_4
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C2_14
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BCycleTest

noncomputable section
namespace JointTopology.Bundles.ChernLine
open SmoothManifolds.TangentData Frames FrameEquivalence SmoothFrames InvariantData
open Specs.Geo0702.Core.Principal Specs.Geo0702.Euler.ExteriorCalculus
open Specs.Geo0702.Euler.DeRhamBridge (comparisonValue)
open P202Specs.CupProduct P202Specs.CohomologyPairs
open Geo0702.Cohomology.Spec
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000

abbrev U := isometryGroup ℂ 1
abbrev Model := MatrixModel U.subtype

/-- Imaginary part of the standard one-dimensional representation. -/
def coord (g : U) : ℝ := (g.val (fun _ => 1) 0).im

/-- On the skew-Hermitian Lie algebra, multiplication by i/(2π)
amounts to taking minus the imaginary component divided by 2π. -/
def Normalized (C : Model) (Q : homogeneous C.H 1) : Prop :=
  ∃ a : SmoothGerm C.L 1, a.val = Filter.Germ.ofFun coord ∧
    ∀ v : PrincipalLieAlgebra C.L, Q.val v = -(v.val a) / (2 * Real.pi)

def resultType : Prop :=
  ∀ C : Model, (∃ Q, Normalized C Q) ∧
  ∀ (Q : homogeneous C.H 1), Normalized C Q →
  ∀ {n : ℕ} {X P : Type} [TopologicalSpace X] [TopologicalSpace P]
    {S : Manifold n .euclidean X} {V : VBundle ℂ X}
    (A : Lift S V) (m : V.Metric) (B : Principal C S P)
    (J : Link U.subtype B.toPrincipalBundle V (some m)), Evaluates (B := B) A J →
  ∀ (ω : PrincipalConnection B) (D : ChernWeil.Assignment B)
    (μ : NaturalCohomologyRing.{0,0} ℤ)
    (F : CoefficientMaps.{0,0} (Int.castRingHom ℝ).toAddMonoidHom),
    comparisonValue S 2 (deRhamClassValue S 2 (D.form 1 Q ω)) =
      absoluteCoefficientMap (Int.castRingHom ℝ).toAddMonoidHom F (TopCat.of X) 2
        (Characteristic.chern μ V 1)

end JointTopology.Bundles.ChernLine
