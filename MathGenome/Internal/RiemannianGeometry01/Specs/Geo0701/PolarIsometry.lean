import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.RegularPolarChart
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.ModelRadius
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.OpenIsometryDerivative
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.C0211

set_option autoImplicit false

namespace Specs.Geo0701.PolarIsometry

open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.TangentData
  SmoothManifolds.MaximalFlowData
open P202.MetricData P202.ConnectionData P202.LeviCivitaData P202.GeodesicData
  P202.CompletenessData P202.ExponentialData P202.CutTimeData P202.CurvatureData
  P202.PolarIntegrationData P202.ConstantCurvaturePolarData P202.SpaceFormData
  P202.ModelPolarData
open Geo0701.Specs.OpenIsometry
open scoped ENNReal

universe u v

variable {n : ℕ} {M : Type u} {X : Type v} [TopologicalSpace M] [TopologicalSpace X]
  {S : SmoothManifold n .euclidean M} {T : SmoothManifold n .euclidean X}

/-- The polar pullback on the open punctured ball, evaluated on radial and
angular components with the angular components in the unit vector's orthogonal complement. -/
def HasPolarMetric (g : RiemannianMetric S) (F : CurveFamily (Phase S))
    (p : M) (r k : ℝ) : Prop :=
  ∀ (t : ℝ) (v : TangentSpace S p), 0 < t → t < r → pairing g p v v = 1 →
  ∀ (a b : ℝ) (w z : TangentSpace S p),
    pairing g p w v = 0 → pairing g p z v = 0 →
    pairing g (fiberExponential F p (t • v))
      (polarDifferential F p t v a w) (polarDifferential F p t v b z) =
      a * b + s k t ^ 2 * pairing g p w z

/-- Every pairing-preserving identification of the center fibers gives mutually
inverse exponential identifications, with their actual metric differentials. -/
def BallIdentification (g : RiemannianMetric S) (h : RiemannianMetric T)
    (F : CurveFamily (Phase S)) (G : CurveFamily (Phase T)) (p : M) (o : X) (r : ℝ) : Prop :=
  let Preserves := fun A : TangentSpace S p ≃ₗ[ℝ] TangentSpace T o =>
    ∀ a b, pairing h o (A a) (A b) = pairing g p a b
  (∃ A, Preserves A) ∧
  ∀ A, Preserves A →
    ∃ f : M → X, ∃ j : X → M,
      OpenIsometryValue g h (metricBall g p r) (metricBall h o r) f j ∧
      f p = o ∧ j o = p ∧
      (∀ w : TangentSpace S p, tangentNorm g p w < r →
        (⟨p, w⟩ : Phase S) ∈ exponentialDomain F ∧
        (⟨o, A w⟩ : Phase T) ∈ exponentialDomain G ∧
        f (fiberExponential F p w) = fiberExponential G o (A w)) ∧
      (∀ z : TangentSpace T o, tangentNorm h o z < r →
        (⟨o, z⟩ : Phase T) ∈ exponentialDomain G ∧
        (⟨p, A.symm z⟩ : Phase S) ∈ exponentialDomain F ∧
        j (fiberExponential G o z) = fiberExponential F p (A.symm z))

/-- The common source hypotheses for the three model cases. -/
def SourceBall (g : RiemannianMetric S) (F : CurveFamily (Phase S))
    (p : M) (r k : ℝ) : Prop :=
  (∀ v : UnitDirection g p, ENNReal.ofReal r ≤ cutTime g F p v) ∧
  HasPolarMetric g F p r k

/-- The comparison argument works for any complete connected target of the
model curvature whose cut times at its pole are at least the open-ball radius. -/
def comparisonType : Prop :=
  ∀ {n : ℕ} {M : Type u} {X : Type v} [TopologicalSpace M] [TopologicalSpace X]
    [ConnectedSpace M] [ConnectedSpace X]
    {S : SmoothManifold n .euclidean M} {T : SmoothManifold n .euclidean X}
    (g : RiemannianMetric S) (h : RiemannianMetric T),
    2 ≤ n → LengthMetricComplete g → LengthMetricComplete h →
    ∀ (C : Connection (tangentBundle S)) (D : Connection (tangentBundle T)),
    IsLeviCivita g C → IsLeviCivita h D →
    ∀ (F : CurveFamily (Phase S)) (G : CurveFamily (Phase T)),
    IsMaximalFamily S C F → IsMaximalFamily T D G →
    ∀ (p : M) (o : X) (r k : ℝ), 0 < r →
    SourceBall g F p r k →
    (∀ v : UnitDirection h o, ENNReal.ofReal r ≤ cutTime h G o v) →
    (∃ R : CurvatureTensor T, RepresentsCurvature D R ∧ ConstantSectional h R k) →
    BallIdentification g h F G p o r

/-- Specialization to every actual Euclidean model, with any finite radius. -/
def euclideanType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S),
    2 ≤ n → LengthMetricComplete g →
    ∀ (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (F : CurveFamily (Phase S)), IsMaximalFamily S C F →
    ∀ (p : M) (r : ℝ), 0 < r → SourceBall g F p r 0 →
    ∀ (B : EuclideanModel n), B.Conclusion →
    ∀ (G : CurveFamily (Phase B.manifold)), IsMaximalFamily B.manifold B.connection G →
    ∀ o, BallIdentification g B.metric F G p o r

/-- Specialization to every round model. The open radius may equal the
spherical comparison radius. -/
def sphericalType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S),
    2 ≤ n → LengthMetricComplete g →
    ∀ (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (F : CurveFamily (Phase S)), IsMaximalFamily S C F →
    ∀ (p : M) (r k : ℝ), 0 < r → 0 < k →
    ENNReal.ofReal r ≤ Specs.Geo0701.ModelFunctions.bValue k → SourceBall g F p r k →
    let a := (Real.sqrt k)⁻¹
    ∀ (B₀ : EuclideanModel (n + 1)) (B : SphericalModel n a B₀), B.Conclusion →
    ∀ (G : CurveFamily (Phase B.manifold)), IsMaximalFamily B.manifold B.connection G →
    ∀ o, BallIdentification g B.metric F G p o r

/-- Specialization to the actual induced hyperboloid model of C02.04. -/
def hyperbolicType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S),
    2 ≤ n → LengthMetricComplete g →
    ∀ (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (F : CurveFamily (Phase S)), IsMaximalFamily S C F →
    ∀ (p : M) (r k : ℝ), 0 < r → k < 0 → SourceBall g F p r k →
    let a := (Real.sqrt (-k))⁻¹
    ∀ [ConnectedSpace (P202.HyperboloidData.Hyperboloid n a)]
      (T : SmoothManifold n .euclidean (P202.HyperboloidData.Hyperboloid n a))
      (h : RiemannianMetric T), HasProjectionChart T → P202.HyperboloidData.IsInduced h →
      LengthMetricComplete h →
    ∀ (D : Connection (tangentBundle T)), IsLeviCivita h D →
    ∀ (G : CurveFamily (Phase T)), IsMaximalFamily T D G →
    ∀ o, BallIdentification g h F G p o r

end Specs.Geo0701.PolarIsometry
