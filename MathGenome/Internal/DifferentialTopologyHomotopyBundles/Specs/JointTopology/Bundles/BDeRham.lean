import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BForms
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.DCup
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Euler.DeRhamBridge

noncomputable section
namespace JointTopology.Bundles.BDeRhamSpec
open Specs.Geo0702.Euler.DeRhamBridge
open P202Specs.CohomologyPairs P202Specs.CupProduct
open Geo0702.Cohomology.Spec
open SmoothManifolds.AtlasData
universe u

/-- Use the same integration family throughout, including on Euclidean models. -/
def comparisonLaws : Prop :=
  integrationComparisonType.{u} ∧ naturalityType.{u} ∧
  gradedComparisonType.{u} ∧ wedgeCupType.{u}

def frontBack : Prop :=
  ∀ (X : TopCat.{u}) (p q : ℕ) (a : (ordinaryCochains ℝ ℝ X).cycles (p : ℤ))
    (b : (ordinaryCochains ℝ ℝ X).cycles (q : ℤ)),
    ∃ c : (ordinaryCochains ℝ ℝ X).cycles ((p+q : ℕ) : ℤ),
      cocycleValue ℝ X (p+q) c = P202Specs.CupProduct.cup ℝ X p q
        (cocycleValue ℝ X p a) (cocycleValue ℝ X q b) ∧
      (singularRing X).product p q ((ordinaryCochains ℝ ℝ X).homologyπ (p : ℤ) a)
        ((ordinaryCochains ℝ ℝ X).homologyπ (q : ℤ) b) =
        (ordinaryCochains ℝ ℝ X).homologyπ ((p+q : ℕ) : ℤ) c

def constants : Prop :=
  ∀ {n : ℕ} {k : SmoothManifolds.ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n k M) (P : (calculus S).GradedProduct),
    (calculus S).IsGradedProduct P →
    ∃ a : (ordinaryCochains ℝ ℝ (TopCat.of M)).cycles 0,
      cocycleValue ℝ (TopCat.of M) 0 a = oneCochain ℝ (TopCat.of M) ∧
      ∀ r : ℝ, comparisonValue S 0 (r • P.one) =
        r • (ordinaryCochains ℝ ℝ (TopCat.of M)).homologyπ 0 a

/-- Includes the real image of integral characteristic classes. -/
def realCoefficients : Prop :=
  coefficientChange_type.{0,u} ∧
  ∀ {R : Type} [CommRing R] (g : R →+* ℝ) (F : CoefficientMaps.{0,u} g.toAddMonoidHom)
    (X : TopCat.{u}) (U : CohomologyRing R X),
    let e := absoluteCoefficientMap g.toAddMonoidHom F X
    letI := U.gradedRing
    letI := (singularRing X).gradedRing
    e 0 (GradedMonoid.GOne.one (A := H R X)) = GradedMonoid.GOne.one (A := H ℝ X) ∧
    ∀ (p q : ℕ) (x : H R X p) (y : H R X q),
      e ((p+q : ℕ) : ℤ) (U.product p q x y) =
        (singularRing X).product p q (e p x) (e q y)

end JointTopology.Bundles.BDeRhamSpec
