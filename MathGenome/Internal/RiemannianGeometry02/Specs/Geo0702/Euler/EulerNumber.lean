import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Euler.DiagonalExpansion
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Euler.EulerClassComparison
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Euler.FiniteBetti

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Specs.Geo0702.Euler.EulerNumber

open Set SmoothManifolds.AtlasData SmoothManifolds.ModelData SmoothManifolds.MapData
  SmoothManifolds.OrientationData SmoothManifolds.ExteriorData
open P202.MetricData P202.ConnectionData P202.ExponentialData P202.GeodesicData
  P202.ConvexNormalData
open P202Specs.EulerPoincare (HomologyFiniteType topologicalEuler)
open Specs.Geo06.ProductTangentSpaces (IsOrdinaryProduct)
open Specs.Geo0702.Core.Geodesics
open Specs.Geo0702.Euler.DiagonalPairing
open Specs.Geo0702.Euler.ExteriorCalculus
open Specs.Geo0702.Euler.DeRhamBridge
open Specs.Geo0702.Euler.ProductIntegration
open _root_.Geo0702.ThomData.Spec (ofSmoothBundle bundlePair IsTangentThomClass eulerClass)
open _root_.Geo0702.Cohomology.Spec (Relative CoefficientMaps absoluteCoefficientMap)

universe u

/-- The real Euler class of the oriented tangent bundle evaluates to the
self-intersection of the diagonal, and this number is the Euler characteristic.
The diagonal representative comes from the first-point/second-endpoint tube,
oriented in the normal direction by the second tangent vector minus the first. -/
def eulerNumberType : Prop :=
  ∀ {m : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold (2*m) .euclidean M}
    (hm : 0 < m) (g : RiemannianMetric S) (o : Orientation S)
    (_ : _root_.Geo0702.IsClosedManifold S),
    let A := ofSmoothBundle (tangentBundle S)
    (∃! t : Relative ℤ (bundlePair A) (Int.ofNat (2*m)), IsTangentThomClass ℤ S (by omega) o t) ∧
    ∃ (hQ : HomologyFiniteType ℚ M)
      (P₀ P : SmoothManifold ((2*m)+(2*m)) .euclidean (M × M))
      (hP : IsOrdinaryProduct S S P)
      (hId : IsSmoothMap P P₀ id)
      (hΔ : IsSmoothMap S P (fun x : M => (x,x)))
      (I : ProjectionIntegration hP o)
      (ε : ℝ) (h : OpenPartialHomeomorph (Phase S) (M × M))
      (U₀ : smoothFormValue P₀ (2*m)) (U : ClosedForm P (2*m)),
      0 < ε ∧
      h.source = {w | tangentNorm g w.1 w.2 < ε} ∧
      h.source ⊆ exponentialDomain (riemannianGeodesicFamilyValue g) ∧
      EqOn h (endpointMap S (riemannianGeodesicFamilyValue g)) h.source ∧
      P₀.smoothStructure.val = maximalExtension ⊤ (endpointAtlas S) ∧
      P.smoothStructure.val = maximalExtension ⊤ (endpointAtlas S) ∧
      sectionSupport U₀.val ⊆ h.target ∧
      U.val = pullbackValue id hId (2*m) U₀ ∧
      IsDiagonalPairing hP o I U hΔ ∧
      (∃ hU : IsCompact (sectionSupport (wedgeValue U.val U.val).val),
        integrateValue (productOrientationValue hP o o).val (wedgeValue U.val U.val) hU =
          (topologicalEuler M hQ : ℝ)) ∧
      ∀ (t : Relative ℤ (bundlePair A) (Int.ofNat (2*m))), IsTangentThomClass ℤ S (by omega) o t →
        ∀ F : CoefficientMaps.{0,u} (Int.castAddHom ℝ),
          let er := absoluteCoefficientMap (Int.castAddHom ℝ) F (TopCat.of M)
            (Int.ofNat (2*m)) (eulerClass ℤ A t)
          comparisonValue S (2*m)
            (deRhamPullbackValue (fun x : M => (x,x)) hΔ (Int.ofNat (2*m))
              (deRhamClassValue P (2*m) U)) = er ∧
          ∀ (ω : ClosedForm S (2*m)) (hω : IsCompact (sectionSupport ω.val.val)),
            comparisonValue S (2*m) (deRhamClassValue S (2*m) ω) = er →
            integrateValue o ω.val hω = (topologicalEuler M hQ : ℝ)

end Specs.Geo0702.Euler.EulerNumber
