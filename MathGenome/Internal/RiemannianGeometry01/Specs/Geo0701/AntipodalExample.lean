import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.TerminalConjugacyExample
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.JacobiVariation

set_option autoImplicit false

namespace Specs.Geo0701.AntipodalExample

open SmoothManifolds.TangentData
  P202.SpaceFormData P202.MetricData P202.GeodesicData P202.CurvatureData
  P202.CurveConnectionData P202.JacobiData P202.JacobiVariationData
  P202.ConstantCurvaturePolarData P202.ExponentialJacobiData P202.TerminalConjugacyData
open Set

/-- Rotation of the initial direction in its plane with a unit normal, fixing
the antipodal axis. The variation is smooth near the central geodesic and
the ambient rotation formula is available for every angle. -/
def rotationConclusion {n : ℕ} {a : ℝ} {A : EuclideanModel (n + 1)}
    (B : SphericalModel n a A) (q : ℝ → Phase B.manifold) : Prop :=
  ∃ (R : CurvatureTensor B.manifold), RepresentsCurvature B.connection R ∧
  ∃ w : TangentSpace B.manifold (q 0).1,
    tangentNorm B.metric (q 0).1 w = 1 ∧ pairing B.metric (q 0).1 w (q 0).2 = 0 ∧
    let P := parallel B.connection D13Unified.OpenTimeInterval.whole q w
    let J := fun t => (a * Real.sin (t / a)) • P t
    P 0 = w ∧
    (∀ t, HasCovariantDerivativeAt B.connection (fun t => (q t).1) P t 0) ∧
    (∀ t, pairing B.metric (q t).1 (P t) (q t).2 = 0) ∧
    IsJacobiField B.connection R univ q J ∧
    J 0 = 0 ∧ J (Real.pi * a) = 0 ∧ J (Real.pi * a / 2) ≠ 0 ∧
    HasCovariantDerivativeAt B.connection (fun t => (q t).1) J 0 w ∧
    (∀ t, pairing B.metric (q t).1 (J t) (q t).2 = 0) ∧
    ConjugateAlong B.manifold B.connection R D13Unified.OpenTimeInterval.whole q
      ⟨0, mem_univ _⟩ ⟨Real.pi * a, mem_univ _⟩ ∧
    ∃ V : GeodesicVariation B.connection q univ,
      IsVariationField V J ∧
      (∀ s : ℝ, V.phase (s, 0) =
        ⟨(q 0).1, Real.cos s • (q 0).2 + Real.sin s • w⟩) ∧
      (∀ s t : ℝ, (V.phase (s, t)).1.val =
        greatCircle a (q 0).1.val
          (Real.cos s • B.ambientVector (q 0).1 (q 0).2 +
           Real.sin s • B.ambientVector (q 0).1 w) t) ∧
      (∀ s : ℝ, (V.phase (s, 0)).1 = (q 0).1 ∧
        (V.phase (s, Real.pi * a)).1.val = -(q 0).1.val) ∧
      (∀ t : ℝ, HasDerivAt (fun s : ℝ => (V.phase (s, t)).1.val)
        ((a * Real.sin (t / a)) • B.ambientVector (q 0).1 w) 0) ∧
      (∀ t, B.ambientVector (q t).1 (J t) =
        (a * Real.sin (t / a)) • B.ambientVector (q 0).1 w) ∧
      ∃ rot : ℝ → E (n + 1) ≃ₗᵢ[ℝ] E (n + 1),
        (∀ s, rot s (B.ambientVector (q 0).1 w) =
          -Real.sin s • B.ambientVector (q 0).1 (q 0).2 +
          Real.cos s • B.ambientVector (q 0).1 w) ∧
        (∀ s t, rot s (q t).1.val = (V.phase (s, t)).1.val) ∧
        ∀ s x, inner ℝ (B.ambientVector (q 0).1 (q 0).2) x = 0 →
          inner ℝ (B.ambientVector (q 0).1 w) x = 0 → rot s x = x

/-- For every initial point and unit direction on the induced round sphere,
the great semicircle minimizes and its terminal point is conjugate. The
rotating plane gives the explicit normal Jacobi field. -/
def antipodalType : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (a : ℝ), 0 < a →
  ∀ (A : EuclideanModel (n + 1)) (B : SphericalModel n a A), B.Conclusion →
  ∀ (p : Sphere n a) (v : TangentSpace B.manifold p),
    tangentNorm B.metric p v = 1 →
    ∀ q : ℝ → Phase B.manifold,
      IsMaximalThrough B.manifold B.connection ⟨p, v⟩ D13Unified.OpenTimeInterval.whole q →
      SemicircleConclusion B p v q ∧ rotationConclusion B q

/-- The induced model exists in every dimension and radius in the example,
and every unit initial datum has a representative with the conclusions. -/
def roundSphereType : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (a : ℝ), 0 < a →
    ∃ (A : EuclideanModel (n + 1)) (B : SphericalModel n a A), B.Conclusion ∧
      ∀ (p : Sphere n a) (v : TangentSpace B.manifold p),
        tangentNorm B.metric p v = 1 →
          ∃ q : ℝ → Phase B.manifold,
            IsMaximalThrough B.manifold B.connection ⟨p, v⟩ D13Unified.OpenTimeInterval.whole q ∧
            SemicircleConclusion B p v q ∧ rotationConclusion B q

end Specs.Geo0701.AntipodalExample
