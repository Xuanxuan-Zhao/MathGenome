import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.ConstantCurvaturePolar

set_option autoImplicit false

namespace Geo0701.Specs.C0211

open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.TangentData
  SmoothManifolds.MaximalFlowData P202.ConnectionData P202.MetricData
  P202.CurveConnectionData P202.LeviCivitaData P202.GeodesicData P202.CurvatureData
  P202.JacobiData P202.ExponentialData P202.ConstantCurvaturePolarData

universe u

/-- The scalar model uses the sine, linear and hyperbolic sine branches of
`s`. Its derivative is `c` for every real curvature. -/
def scalarModelType : Prop :=
  ∀ k : ℝ, s k 0 = 0 ∧ c k 0 = 1 ∧
    (∀ t, HasDerivAt (s k) (c k t) t) ∧
    (∀ t, HasDerivAt (c k) (-k * s k t) t) ∧
    (∀ t, deriv (deriv (s k)) t + k * s k t = 0) ∧ deriv (s k) 0 = 1

/-- The prescribed normal Jacobi field exists on the geodesic's interval,
and every Jacobi field with those initial data agrees with it there. -/
def normalJacobiType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n .euclidean M) (g : RiemannianMetric S)
    (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (R : CurvatureTensor S), RepresentsCurvature C R →
    ∀ k : ℝ, ConstantSectional g R k →
    ∀ (I : D13Unified.OpenTimeInterval) (q : ℝ → Phase S),
      IsGeodesicOn S C I.carrier q → 0 ∈ I.carrier →
      (∀ t ∈ I.carrier, pairing g (q t).1 (q t).2 (q t).2 = 1) →
    ∀ w : TangentSpace S (q 0).1, pairing g (q 0).1 w (q 0).2 = 0 →
      let J := fun t => s k t • parallel C I q w t
      IsJacobiField C R I.carrier q J ∧ J 0 = 0 ∧
      HasCovariantDerivativeAt C (fun t => (q t).1) J 0 w ∧
      (∀ t ∈ I.carrier, pairing g (q t).1 (J t) (q t).2 = 0) ∧
      ∀ K : (t : ℝ) → TangentSpace S (q t).1,
        IsJacobiField C R I.carrier q K → K 0 = 0 →
        HasCovariantDerivativeAt C (fun t => (q t).1) K 0 w →
        ∀ t ∈ I.carrier, K t = J t

/-- Pair the polar exponential differential on arbitrary radial and angular
inputs. The unit sphere's tangent space at `v` is `vᗮ`, with the pairing
induced by `g` at `p`. The formula includes all nonzero radii in the
exponential domain, including radii with `s k t = 0`. -/
def polarMetricType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n .euclidean M) (g : RiemannianMetric S)
    (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (R : CurvatureTensor S), RepresentsCurvature C R →
    ∀ k : ℝ, ConstantSectional g R k →
    ∀ (F : CurveFamily (Phase S)), IsMaximalFamily S C F →
    ∀ (p : M) (t : ℝ) (v : TangentSpace S p), t ≠ 0 →
      pairing g p v v = 1 → (⟨p, t • v⟩ : Phase S) ∈ exponentialDomain F →
    ∀ (a b : ℝ) (w z : TangentSpace S p),
      pairing g p w v = 0 → pairing g p z v = 0 →
      pairing g (fiberExponential F p (t • v))
        (polarDifferential F p t v a w) (polarDifferential F p t v b z) =
        a * b + s k t ^ 2 * pairing g p w z

/-- On a normal ball the polar exponential is the inverse normal chart
in polar parameters, and the pullback is the coordinate metric. -/
def normalBallMetricType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n .euclidean M) (g : RiemannianMetric S)
    (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (R : CurvatureTensor S), RepresentsCurvature C R →
    ∀ k : ℝ, ConstantSectional g R k →
    ∀ (F : CurveFamily (Phase S)), IsMaximalFamily S C F →
    ∀ (p : M) (E : TangentSpace S p ≃ₗ[ℝ] Euclidean n),
      IsOrthonormalCoordinates g p E →
    ∀ (r : ℝ) (d : ModelChart n .euclidean M), IsNormalChart g F p E r d →
    ∀ (t : ℝ) (v : TangentSpace S p), 0 < t → t < r → pairing g p v v = 1 →
      fiberExponential F p (t • v) = d.symm ⟨E (t • v), by simp [modelSet]⟩ ∧
      ∀ (a b : ℝ) (w z : TangentSpace S p),
        pairing g p w v = 0 → pairing g p z v = 0 →
        pairing g (fiberExponential F p (t • v))
          (polarDifferential F p t v a w) (polarDifferential F p t v b z) =
          a * b + s k t ^ 2 * pairing g p w z

end Geo0701.Specs.C0211
