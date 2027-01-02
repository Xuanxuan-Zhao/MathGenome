import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ChernSmoothLift
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ChernLocalFrames

noncomputable section
namespace IndexGeometry.GEO12.ChernPrincipalComparison
open TOP05 Characteristic JointTopology.Bundles InvariantData
open Specs.Geo0702.Core.Principal FormData SmoothManifolds
open Specs.Geo0702.Euler.ExteriorCalculus
open Specs.Geo0702.Euler.DeRhamBridge (comparisonValue)
open Geo0702.Cohomology.Spec P202Specs.CohomologyPairs
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] SmoothManifolds.TangentData.smoothGermAlgebra

def AtPoint {M : Manifold} {W : SmoothBundle M ℂ} (D : W.Connection)
    (k : ℕ) (w : smoothFormValue M.presentation (2*k)) (x : M) : Prop :=
  ∃ (m : ℕ) (X : Type) (_ : TopologicalSpace X) (S : SmoothManifold m .euclidean X)
    (f : X → M) (hf : MapData.IsSmoothMap S M.presentation f) (y : X)
    (_ : f y = x) (t : Tangent M (f y) →ₗ[ℝ] TangentData.TangentSpace S y)
    (_ : ∀ v, differential S M.presentation f hf y (t v) = Atlas.tangentEquiv M (f y) v)
    (d : ℕ) (G : Type) (_ : TopologicalSpace G) (_ : Group G)
    (L : SmoothManifold d .euclidean G) (H : LieStructure L)
    (A : LieForm S L 1) (Q : homogeneous H k)
    (ρ : PrincipalLieAlgebra L →ₗ[ℝ] Mat W.rank) (g : (Mat W.rank)ˣ),
    (∀ z, (Q.val z : ℂ) = (Chern.total (ρ z)).coeff k) ∧
    pullbackValue (S := S) (T := M.presentation) f hf (2*k) w =
      characteristicForm (S := S) Q A ∧
    ∀ i j, bundleMatrix D (f y) (Geometry.basis (f y) i) (Geometry.basis (f y) j) =
      g.val * ρ (∑ l, ExteriorData.evaluate _ 2 (((localCurvature H A) l).val y)
        ![t (Geometry.basis (f y) i), t (Geometry.basis (f y) j)] • lieBasisVector L l) * g.inv

def realizeType : Prop :=
  ∀ (M : Manifold), Closed M → ∀ (μ : ChernSpec.ZRing)
    (W : SmoothBundle M ℂ) (V : PlaneBundle ℂ M) (u : Forget.Underlying W V)
    (D : W.Connection) (h : W.Metric), Integration.Compatible D h → ∀ k : ℕ,
  ∃ (w : (canonicalCalculusValue M.presentation).val.closed (2*k))
    (G : CoefficientMaps.{0,0} (Int.castRingHom ℝ).toAddMonoidHom),
    comparisonValue M.presentation (2*k) (deRhamClassValue M.presentation (2*k) w) =
      absoluteCoefficientMap (Int.castRingHom ℝ).toAddMonoidHom G (TopCat.of M)
        ((2*k : ℕ) : ℤ) (JointTopology.Characteristic.chern μ (ChernForms.fixed u) k) ∧
    ∀ x, AtPoint D k w.val x

end IndexGeometry.GEO12.ChernPrincipalComparison
