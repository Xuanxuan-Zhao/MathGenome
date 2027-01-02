import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.DeRhamCompare
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Euler.DeRhamBridge
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.AtlasComparison
noncomputable section
open CategoryTheory HomologicalComplex
open P202Specs.SingularChains P202Specs.SmoothSingularComparison
open P202Specs.DeRhamComparison P202Specs.EilenbergZilber
open Specs.Geo0702.Euler.ExteriorCalculus
namespace IndexGeometry.GEO12.DeRhamCompare.FundamentalIntegration
open Forms Geometry SmoothManifolds
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 500000
variable {M : Manifold} {q : ℕ}

def realChains (M : Manifold) (q : ℕ) :
    IC M q →ₗ[ℤ] Chains ℝ (TopCat.of M) q :=
  Finsupp.llift _ ℤ ℤ _ (fun σ => Finsupp.single σ 1)
abbrev RC (M : Manifold) := complex ℝ ℝ (TopCat.of M)
abbrev SmoothRep (M : Manifold) (q : ℕ) :=
  (smoothOrdinaryComplex M.presentation).cycles (q : ℤ)

def repChain (w : SmoothRep M q) : smoothModule M.presentation q :=
  (smoothDegreeIso M.presentation q).hom
    ((smoothOrdinaryComplex M.presentation).iCycles (q : ℤ) w)

def Represents (w : SmoothRep M q) (z : IC M q) : Prop :=
  ∃ c : (RC M).cycles q, (RC M).iCycles q c = realChains M q z ∧
    (ordinaryHomologyIso ℝ (TopCat.of M) q).inv ((RC M).homologyπ q c) =
      homologyMap (ordinaryInclusion M.presentation) (q : ℤ)
        ((smoothOrdinaryComplex M.presentation).homologyπ (q : ℤ) w)

end IndexGeometry.GEO12.DeRhamCompare.FundamentalIntegration

namespace Specs.IndexGeometry.GEO12.DeRhamCompare.FundamentalIntegration
open _root_.IndexGeometry.GEO12 _root_.IndexGeometry.GEO12.Forms
open _root_.IndexGeometry.GEO12.Geometry _root_.IndexGeometry.GEO12.DeRhamCompare
open _root_.IndexGeometry.GEO12.DeRhamCompare.FundamentalIntegration _root_.SmoothManifolds
set_option maxHeartbeats 800000

def evaluation : Prop :=
  ∀ (M : Manifold), Closed M → ∀ (o : Orientation M) (P : ChartPartition M)
    (z : IC M M.dim), Fundamental o z → ∀ (w : SmoothRep M M.dim), Represents w z →
    ∀ (a : ScalarForm M ℝ M.dim), SmoothScalar a →
    ∀ (ω : smoothFormValue M.presentation M.dim),
    (∀ x v, ExteriorData.evaluate (TangentData.TangentSpace M.presentation x) M.dim (ω.val x)
      (fun i => Atlas.tangentEquiv M x (v i)) = a x v) →
    P202Specs.DeRhamRing.integralCochain M.presentation (_root_.Specs.Geo0702.Euler.ExteriorCalculus.cotangentValue M.presentation)
      ω.val (repChain w).val = integrateForm o P a

end Specs.IndexGeometry.GEO12.DeRhamCompare.FundamentalIntegration
