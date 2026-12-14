import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.ModelHinge
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.TriangleData

set_option autoImplicit false

noncomputable section

open scoped ENNReal

namespace Specs.Geo0701.ModelTriangle

open SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.SpaceFormData P202.HyperboloidData P202.MetricData P202.ConnectionData
  P202.LeviCivitaData P202.GeodesicData P202.CompletenessData P202.HopfRinowData
  P202.CompleteExponentialData P202.CurvatureData P202.ModelPolarData P202.ConstantCurvaturePolarData
open ModelHinge TriangleData Set

/-- The upper end of the range of opposite lengths, including the fold at the
antipode in the spherical case. -/
def oppositeUpper (k a d : ℝ) : ℝ :=
  if 0 < k then min (a + d) (2 * (ModelFunctions.bValue k).toReal - a - d)
  else a + d

/-- The three metric triangle inequalities and the strict spherical perimeter
restriction. Here the sides of lengths `a` and `d` share the pole. -/
def AdmissibleLengths (k a d e : ℝ) : Prop :=
  0 ≤ a ∧ 0 ≤ d ∧ 0 ≤ e ∧ a ≤ d + e ∧ d ≤ a + e ∧ e ≤ a + d ∧
    (0 < k → a + d + e < 2 * (ModelFunctions.bValue k).toReal)

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M}

def TriangleGeometry (k : ℝ) (g : RiemannianMetric S)
    (C : Connection (tangentBundle S)) : Prop :=
  (∀ (p : M) (a d : ℝ), a ∈ ModelFunctions.comparisonIntervalValue k →
    d ∈ ModelFunctions.comparisonIntervalValue k →
    ∃ f : ℝ → ℝ,
      ContinuousOn f (Icc 0 Real.pi) ∧ StrictMonoOn f (Icc 0 Real.pi) ∧
      f 0 = |a - d| ∧ f Real.pi = oppositeUpper k a d ∧
      (∀ β ∈ Icc 0 Real.pi,
        ∃ (u v : TangentSpace S p) (q r : ℝ → Phase S),
          IsUnitRay g C p u q ∧ IsUnitRay g C p v r ∧
          Real.arccos (pairing g p u v) = β) ∧
      ∀ (u v : TangentSpace S p) (q r : ℝ → Phase S),
        IsUnitRay g C p u q → IsUnitRay g C p v r →
        lengthDistance g (q a).1 (r d).1 = f (Real.arccos (pairing g p u v))) ∧
  (∀ (p : M) (a d e : ℝ), AdmissibleLengths k a d e →
    ENNReal.ofReal a < ModelFunctions.bValue k ∧
    ENNReal.ofReal d < ModelFunctions.bValue k ∧
    ENNReal.ofReal e < ModelFunctions.bValue k ∧
    ∃ T : Triangle g C,
      T.vertex 0 = p ∧
      (T.side 0).length = a ∧ (T.side 1).length = e ∧ (T.side 2).length = d) ∧
  ∀ (p x y : M) (s : Side g C p x) (t : Side g C p y)
    (hs : 0 < s.length) (ht : 0 < t.length),
    ENNReal.ofReal s.length < ModelFunctions.bValue k →
    ENNReal.ofReal t.length < ModelFunctions.bValue k →
    (lengthDistance g x y = |s.length - t.length| → includedAngle s t hs ht = 0) ∧
    (lengthDistance g x y = s.length + t.length → includedAngle s t hs ht = Real.pi)

def euclideanType : Prop :=
  ∀ G : EuclideanModel 2, G.Conclusion → TriangleGeometry 0 G.metric G.connection

def sphericalType : Prop :=
  ∀ (k : ℝ), 0 < k →
    ∀ (A : EuclideanModel 3) (B : SphericalModel 2 (Real.sqrt k)⁻¹ A), B.Conclusion →
      TriangleGeometry k B.metric B.connection

def hyperbolicType : Prop :=
  ∀ (k : ℝ), k < 0 →
    let R := (Real.sqrt (-k))⁻¹
    ∀ (S : SmoothManifold 2 .euclidean (Hyperboloid 2 R))
      (g : RiemannianMetric S) (C : Connection (tangentBundle S)),
      HasProjectionChart S → IsInduced g → IsLeviCivita g C →
      ConnectedSpace (Hyperboloid 2 R) → LengthMetricComplete g →
      TriangleGeometry k g C

/-- Existence on the actual complete simply connected model surfaces. -/
def modelsType : Prop :=
  (∃ G : EuclideanModel 2, G.Conclusion ∧ TriangleGeometry 0 G.metric G.connection) ∧
  (∀ (k : ℝ), 0 < k →
    ∃ (A : EuclideanModel 3) (B : SphericalModel 2 (Real.sqrt k)⁻¹ A),
      B.Conclusion ∧ TriangleGeometry k B.metric B.connection ∧
      ∃ R : CurvatureTensor B.manifold,
        RepresentsCurvature B.connection R ∧ ConstantSectional B.metric R k) ∧
  ∀ (k : ℝ), k < 0 →
    let R := (Real.sqrt (-k))⁻¹
    ∃ (S : SmoothManifold 2 .euclidean (Hyperboloid 2 R))
      (g : RiemannianMetric S) (C : Connection (tangentBundle S)),
      HasProjectionChart S ∧ IsInduced g ∧ IsLeviCivita g C ∧
      ConnectedSpace (Hyperboloid 2 R) ∧ SimplyConnectedSpace (Hyperboloid 2 R) ∧
      LengthMetricComplete g ∧ TriangleGeometry k g C ∧
      ∃ T : CurvatureTensor S, RepresentsCurvature C T ∧ ConstantSectional g T k

end Specs.Geo0701.ModelTriangle
