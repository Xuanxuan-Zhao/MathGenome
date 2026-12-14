import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.C0204
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.ModelFunctions
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.ModelPolarDomains
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.MyersDiameterCompact

set_option autoImplicit false

noncomputable section

open scoped ENNReal

namespace Specs.Geo0701.ModelRadius

open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.TangentData
  SmoothManifolds.MaximalFlowData
open P202.SpaceFormData P202.ModelPolarData P202.ExponentialData P202.GeodesicData
  P202.MetricData P202.ConnectionData P202.LeviCivitaData P202.CurvatureData
  P202.CompletenessData P202.HopfRinowData P202.ConstantCurvaturePolarData
open P202.HyperboloidData (Hyperboloid IsInduced lorentz)

/-- The full spherical chart is an intrinsic open ball. The distance assertion
for its radial geodesics includes the boundary, which is the cut radius. -/
def SphericalBallGeometry {n : ℕ} {a : ℝ} {A : EuclideanModel (n + 1)}
    (B : SphericalModel n a A) : Prop :=
  SphericalNormalGeometry B ∧
  ∀ (F : CurveFamily (Phase B.manifold)), IsMaximalFamily B.manifold B.connection F →
    ∀ p : Sphere n a,
      (∃ (E : TangentSpace B.manifold p ≃ₗ[ℝ] Euclidean n)
        (c : ModelChart n .euclidean (Sphere n a)),
        IsOrthonormalCoordinates B.metric p E ∧
        IsNormalChart B.metric F p E (Real.pi * a) c ∧
        c.source = {q | modelDistance B.metric p q < Real.pi * a}) ∧
      ∀ v : TangentSpace B.manifold p,
        modelDistance B.metric p (fiberExponential F p v) = tangentNorm B.metric p v ↔
          tangentNorm B.metric p v ≤ Real.pi * a

/-- The distance law holds on the entire sphere. In particular the diameter
is attained exactly at antipodal pairs and the two pole distances sum to it. -/
def SphericalDistances {n : ℕ} {a : ℝ} {A : EuclideanModel (n + 1)}
    (B : SphericalModel n a A) : Prop :=
  P202.MyersData.lengthDiameter B.metric = Real.pi * a ∧
  ∀ p : Sphere n a,
    (∀ q : Sphere n a,
      modelDistance B.metric p q = a * Real.arccos (inner ℝ p.val q.val / a ^ 2) ∧
      modelDistance B.metric p q ≤ Real.pi * a ∧
      (modelDistance B.metric p q = Real.pi * a ↔ q.val = -p.val)) ∧
    ∃ p' : Sphere n a, p'.val = -p.val ∧
      ∀ q : Sphere n a,
        modelDistance B.metric p q + modelDistance B.metric p' q = Real.pi * a

def HyperbolicDistance {n : ℕ} {a : ℝ}
    {S : SmoothManifold n .euclidean (Hyperboloid n a)} (g : RiemannianMetric S) : Prop :=
  ∀ p q : Hyperboloid n a,
    Real.cosh (modelDistance g p q / a) = -lorentz p.val q.val / a ^ 2

def euclideanType : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ G : EuclideanModel n, G.Conclusion →
    GlobalNormalGeometry G.metric G.connection

def sphericalType : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (a : ℝ), 0 < a →
    ∀ (A : EuclideanModel (n + 1)) (B : SphericalModel n a A), B.Conclusion →
      SphericalBallGeometry B ∧ SphericalDistances B

def hyperbolicType : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (a : ℝ), 0 < a →
    ∀ (S : SmoothManifold n .euclidean (Hyperboloid n a))
      (g : RiemannianMetric S) (C : Connection (tangentBundle S)),
      HasProjectionChart S → IsInduced g → IsLeviCivita g C →
      GlobalNormalGeometry g C ∧ HyperbolicDistance g ∧
      ∃ R : CurvatureTensor S, RepresentsCurvature C R ∧ ConstantSectional g R (-(a ^ 2)⁻¹)

/-- The normal domains are realized on the complete simply connected models
of C02.04. In the finite case the normal radius is exactly the comparison
radius; at infinite radius the normal chart is global. -/
def modelsType : Prop :=
  ∀ (n : ℕ), 2 ≤ n →
    ((Specs.Geo0701.ModelFunctions.bValue 0 = ⊤) ∧
      ∃ G : EuclideanModel n, G.Conclusion ∧ GlobalNormalGeometry G.metric G.connection) ∧
    (∀ (k : ℝ), 0 < k →
      let a := (Real.sqrt k)⁻¹
      Specs.Geo0701.ModelFunctions.bValue k = ENNReal.ofReal (Real.pi * a) ∧
      ∃ (A : EuclideanModel (n + 1)) (B : SphericalModel n a A),
        B.Conclusion ∧ SphericalBallGeometry B ∧ SphericalDistances B ∧
        ∃ R : CurvatureTensor B.manifold,
          RepresentsCurvature B.connection R ∧ ConstantSectional B.metric R k) ∧
    (∀ (k : ℝ), k < 0 →
      let a := (Real.sqrt (-k))⁻¹
      Specs.Geo0701.ModelFunctions.bValue k = ⊤ ∧
      ∃ (S : SmoothManifold n .euclidean (Hyperboloid n a)) (g : RiemannianMetric S)
        (C : Connection (tangentBundle S)),
        HasProjectionChart S ∧ IsInduced g ∧ IsLeviCivita g C ∧
        ConnectedSpace (Hyperboloid n a) ∧ SimplyConnectedSpace (Hyperboloid n a) ∧
        LengthMetricComplete g ∧ GeodesicallyComplete S C ∧
        GlobalNormalGeometry g C ∧ HyperbolicDistance g ∧
        ∃ R : CurvatureTensor S, RepresentsCurvature C R ∧ ConstantSectional g R k)

end Specs.Geo0701.ModelRadius
