import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BChernForm
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BEulerForm
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C2_16
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BInduced

noncomputable section
namespace JointTopology.Bundles.NormalizedForms
open Frames FrameEquivalence SmoothFrames InvariantData
open Specs.Geo0702.Core.Principal Specs.Geo0702.Euler.ExteriorCalculus
open Specs.Geo0702.Euler.DeRhamBridge (comparisonValue)
open P202Specs.CupProduct P202Specs.CohomologyPairs
open Geo0702.Cohomology.Spec
open CategoryTheory BundleOrientationSpec BOrientationSpec EulerSpec
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
universe u v

/-- Compare in degree 4j, allowing any unitary connection on the scalar
extension. In particular the real and imaginary columns may carry the
same metric connection, as in Induced.complexType. -/
def pontryaginType : Prop :=
  ∀ (r : ℕ) (C : ChernForm.Model r) (j : ℕ)
    (Q : homogeneous C.H (2*j)), ChernForm.Normalized C (2*j) Q →
  ∀ {n : ℕ} {X P : Type} [TopologicalSpace X] [TopologicalSpace P]
    {S : Manifold n .euclidean X} {V : VBundle ℝ X}
    (T : Characteristic.Complexification V)
    (A : Lift S T.W) (m : T.W.Metric) (B : Principal C S P)
    (J : Link (ChernForm.U r).subtype B.toPrincipalBundle T.W (some m)),
    Evaluates (B := B) A J →
  ∀ (ω : PrincipalConnection B) (D : ChernWeil.Assignment B)
    (μ : NaturalCohomologyRing.{0,0} ℤ)
    (F : CoefficientMaps.{0,0} (Int.castRingHom ℝ).toAddMonoidHom),
    cast (congrArg (fun k : ℕ => (Absolute ℝ (TopCat.of X) (k : ℤ) : Type))
      (show 2*(2*j) = 4*j by omega))
      (comparisonValue S (2*(2*j)) (deRhamClassValue S (2*(2*j))
        ((-1 : ℤ)^j • D.form (2*j) Q ω))) =
      absoluteCoefficientMap (Int.castRingHom ℝ).toAddMonoidHom F (TopCat.of X)
        ((4*j : ℕ) : ℤ) (Characteristic.pontryaginValue μ T j)

attribute [-instance] AddCommGroup.toIntModule
def oddType : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] (V : VBundle ℝ X) (O : Orientation V)
    (h : 0 < V.rank), Odd V.rank →
    ∀ t : constLine ℤ X ≅ O.system, orientedEuler V O ℝ h t = 0

def comparisonType : Prop :=
  ChernForm.resultType ∧ Induced.complexType.{u} ∧ pontryaginType ∧
  Pfaffian.normalizationType ∧ EulerForm.comparisonType.{u,v} ∧ oddType.{u}

end JointTopology.Bundles.NormalizedForms
