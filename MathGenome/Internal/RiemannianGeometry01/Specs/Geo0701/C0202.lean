import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.SectionalRecovery
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.RicciScalarBianchi

set_option autoImplicit false

namespace Geo0701.Specs.C0202

open SmoothManifolds (ModelKind)
open SmoothManifolds.AtlasData SmoothManifolds.TangentData
open SmoothManifolds.BundleOperationsData (TangentIndex)
open P202.ConnectionData P202.MetricData P202.LeviCivitaData
open P202.CurvatureData P202.SectionalData P202.RicciData

universe u

/-- The sectional quotient determines an algebraic curvature tensor at a point,
with no dimension restriction. -/
def sectionalRecoveryType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} (g : RiemannianMetric S) (p : M)
    (r s : FourTensor (TangentSpace S p)),
    CurvatureSymmetries (fun x y z w => r x y z w) →
    CurvatureSymmetries (fun x y z w => s x y z w) →
    (∀ (x y : TangentSpace S p), LinearIndependent ℝ ![x, y] →
      r x y y x / (pairing g p x x * pairing g p y y - pairing g p x y ^ 2) =
      s x y y x / (pairing g p x x * pairing g p y y - pairing g p x y ^ 2)) →
    r = s

/-- Sectional curvature depends on the plane spanned by the independent pair. -/
def sectionalBasisIndependentType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} (g : RiemannianMetric S)
    (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (T : CurvatureTensor S), RepresentsCurvature C T →
    ∀ (p : M) (X Y U V : TangentSpace S p)
      (hXY : LinearIndependent ℝ ![X, Y]) (hUV : LinearIndependent ℝ ![U, V]),
      Submodule.span ℝ ({X, Y} : Set (TangentSpace S p)) =
        Submodule.span ℝ ({U, V} : Set (TangentSpace S p)) →
      sectionalCurvature g T p X Y hXY = sectionalCurvature g T p U V hUV

/-- Both intrinsic traces are computed by the stated sums in every orthonormal frame. -/
def orthonormalContractionsType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} (g : RiemannianMetric S) (T : CurvatureTensor S)
    (p : M) (b : Module.Basis (Fin n) ℝ (TangentSpace S p)),
    IsOrthonormalBasis g p b →
    (∀ Y Z, ricci T p Y Z = ∑ i, curvatureForm g T p (b i) Y Z (b i)) ∧
    scalarCurvature g T p = ∑ i, ricci T p (b i) (b i)

/-- The two sums are independent of which orthonormal frame is used. -/
def contractionFrameIndependenceType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} (g : RiemannianMetric S) (T : CurvatureTensor S)
    (p : M) (b c : Module.Basis (Fin n) ℝ (TangentSpace S p)),
    IsOrthonormalBasis g p b → IsOrthonormalBasis g p c →
    (∀ Y Z, (∑ i, curvatureForm g T p (b i) Y Z (b i)) =
      ∑ i, curvatureForm g T p (c i) Y Z (c i)) ∧
    (∑ i, ricci T p (b i) (b i)) = ∑ i, ricci T p (c i) (c i)

def ricciSymmetricType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} (g : RiemannianMetric S)
    (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (T : CurvatureTensor S), RepresentsCurvature C T →
    ∀ (p : M) (Y Z : TangentSpace S p), ricci T p Y Z = ricci T p Z Y

/-- The contracted second Bianchi identity as an equality on tangent vectors. -/
def contractedBianchiType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} (g : RiemannianMetric S)
    (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (T : CurvatureTensor S), RepresentsCurvature C T →
    ∀ (p : M) (Z : TangentSpace S p),
      divergenceRicci g C T p Z =
        (1 / 2 : ℝ) * scalarDerivative S (scalarCurvature g T) p Z

/-- The inverse-metric contraction in any chart of the maximal smooth atlas. -/
def contractedBianchiCoordinatesType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} (g : RiemannianMetric S)
    (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (T : CurvatureTensor S), RepresentsCurvature C T →
    ∀ (c : TangentIndex S) (p : M),
    p ∈ (tangentBundle S).baseSet c → ∀ k : Fin n,
      (∑ i, ∑ j, (metricMatrix g c p)⁻¹ i j *
        ricciDerivative C T p (coordinateVector c i p) (coordinateVector c j p)
          (coordinateVector c k p)) =
      (1 / 2 : ℝ) * scalarDerivative S (scalarCurvature g T) p (coordinateVector c k p)

end Geo0701.Specs.C0202
