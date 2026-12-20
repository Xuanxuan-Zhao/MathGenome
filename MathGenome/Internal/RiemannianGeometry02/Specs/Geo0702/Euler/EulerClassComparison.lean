import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Euler.AngularPeriod
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Euler.DeRhamBridge
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Topology.ThomData

noncomputable section

set_option autoImplicit false

namespace Specs.Geo0702.Euler.EulerClassComparison

open SmoothManifolds.AtlasData SmoothManifolds.ModelData
  SmoothManifolds.BundleData SmoothManifolds.BundleMetricData
open P202.ConnectionData
open _root_.Geo0702.BundleData (IsMetricCompatible)
open _root_.Geo0702.FrameData (BundleOrientation)
open _root_.Geo0702.ThomData.Spec (ofSmoothBundle bundlePair HasFiberValues eulerClass)
open _root_.Geo0702.Cohomology.Spec
open Specs.Geo0702.Euler.ExteriorCalculus Specs.Geo0702.Euler.DeRhamBridge
open Specs.Geo0702.Euler.PfaffianAlgebra (IsEulerForm)

universe u v

/-- The normalized Pfaffian represents the real image of the zero-section
pullback of the integral Thom class. The fibre test uses the original smooth
bundle orientation on the ordered bases of the affine generators. -/
def eulerClassComparisonType : Prop :=
  ∀ {n m : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} {ι : Type v} {E : M → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean (2*m)) E)]
    {B : SmoothVectorBundle S (2*m) ι E}
    (hm : 0 < m) (g : SmoothFiberMetric B) (o : BundleOrientation B)
    (C : Connection B) (hC : IsMetricCompatible C g.form),
    let A := ofSmoothBundle B
    let positive (p : M) (b : Module.Basis (Fin (2*m)) ℝ (E p)) :=
      b.orientation = o.fiber p
    let thom := HasFiberValues ℤ A positive
    (∃! t, thom t) ∧
      (∃ ω : (calculus S).closed (2*m), IsEulerForm hm g o C hC ω.val) ∧
      ∀ (t : Relative ℤ (bundlePair A) (2*m : ℕ)), thom t →
        ∀ (F : CoefficientMaps.{0,u} (Int.castAddHom ℝ))
          (ω : (calculus S).closed (2*m)), IsEulerForm hm g o C hC ω.val →
          comparisonValue S (2*m) (deRhamClassValue S (2*m) ω) =
            absoluteCoefficientMap (Int.castAddHom ℝ) F (TopCat.of M)
              (2*m : ℕ) (eulerClass ℤ A t)

end Specs.Geo0702.Euler.EulerClassComparison
