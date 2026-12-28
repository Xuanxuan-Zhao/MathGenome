import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BTorusLines
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C2_12
import Mathlib.Algebra.MvPolynomial.Basic

noncomputable section
namespace JointTopology.Bundles.UniversalRings
open TorusLines Frames Specs.Geo0702.Core.Principal P202Specs.CupProduct
open JointTopology.Characteristic
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

/-- The infinite Grassmann model, with its associated standard bundle in
positive rank. In rank zero the Grassmannian is a point. -/
def Rings (K R : Type) [RCLike K] [CommRing R] (d : ℕ) (std : DiskSpec.E d → K) : Prop :=
  ∀ (μ : NaturalCohomologyRing.{0,0} R) (r : ℕ),
    letI := (μ.ring (TopCat.of (B K r))).gradedRing
    letI := (μ.ring (TopCat.of (B K r))).algebra
    ∃ e : MvPolynomial (Fin r) R ≃ₐ[R] HStar R (TopCat.of (B K r)),
      1 ≤ r → ∃ (U : PrincipalBundle (isometryGroup K r) (B K r) (E K r))
        (V : VBundle K (B K r)) (m : V.Metric),
        Standard U ∧ Nonempty (FrameEquivalence.Link (isometryGroup K r).subtype U V (some m)) ∧
        ∀ i : Fin r, e (MvPolynomial.X i) =
          DirectSum.of _ (d * (i.val+1)) (classes μ std V (i.val+1))

def realType : Prop := Rings ℝ (ZMod 2) 1 (fun z => z 0)
def complexType : Prop := Rings ℂ ℤ 2 (fun z => (z 0 : ℂ) + Complex.I * z 1)
end JointTopology.Bundles.UniversalRings
