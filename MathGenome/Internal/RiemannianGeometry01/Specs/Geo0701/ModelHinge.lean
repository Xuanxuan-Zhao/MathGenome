import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.ModelRadius

set_option autoImplicit false

noncomputable section

namespace Specs.Geo0701.ModelHinge

open SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.SpaceFormData P202.HyperboloidData P202.ModelPolarData
  P202.MetricData P202.ConnectionData P202.LeviCivitaData P202.GeodesicData

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M}

/-- The complete phase geodesic extending a unit ray with the given initial data. -/
def IsUnitRay (g : RiemannianMetric S) (C : Connection (tangentBundle S))
    (p : M) (v : TangentSpace S p) (q : ℝ → Phase S) : Prop :=
  q 0 = ⟨p, v⟩ ∧ IsGeodesicOn S C Set.univ q ∧
    ∀ t, tangentNorm g (q t).1 (q t).2 = 1

/-- The opposite length is unrestricted. In particular the spherical law
includes opposite endpoints at distance equal to the cut radius. -/
def CosineLaw (k a d β e : ℝ) : Prop :=
  if k = 0 then e ^ 2 = a ^ 2 + d ^ 2 - 2 * a * d * Real.cos β
  else
    deriv (ModelFunctions.sValue k) e =
      deriv (ModelFunctions.sValue k) a * deriv (ModelFunctions.sValue k) d +
        k * ModelFunctions.sValue k a * ModelFunctions.sValue k d * Real.cos β

/-- Ray existence at every pole, radial minimization below the model radius,
and the distance law for every pair of rays. -/
def HingeGeometry (k : ℝ) (g : RiemannianMetric S)
    (C : Connection (tangentBundle S)) : Prop :=
  ∀ p : M,
    (∀ β ∈ Set.Icc 0 Real.pi,
      ∃ (u v : TangentSpace S p) (q r : ℝ → Phase S),
        IsUnitRay g C p u q ∧ IsUnitRay g C p v r ∧
          Real.arccos (pairing g p u v) = β) ∧
    (∀ (u : TangentSpace S p) (q : ℝ → Phase S), IsUnitRay g C p u q →
      ∀ a ∈ ModelFunctions.comparisonIntervalValue k, modelDistance g p (q a).1 = a) ∧
    (∀ (u v : TangentSpace S p) (q r : ℝ → Phase S),
      IsUnitRay g C p u q → IsUnitRay g C p v r →
      ∀ a ∈ ModelFunctions.comparisonIntervalValue k,
      ∀ d ∈ ModelFunctions.comparisonIntervalValue k,
        CosineLaw k a d (Real.arccos (pairing g p u v))
          (modelDistance g (q a).1 (r d).1))

def euclideanType : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ G : EuclideanModel n, G.Conclusion →
    HingeGeometry 0 G.metric G.connection

def sphericalType : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ k : ℝ, 0 < k →
    let R := (Real.sqrt k)⁻¹
    ∀ (A : EuclideanModel (n + 1)) (B : SphericalModel n R A), B.Conclusion →
      HingeGeometry k B.metric B.connection

def hyperbolicType : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ k : ℝ, k < 0 →
    let R := (Real.sqrt (-k))⁻¹
    ∀ (S : SmoothManifold n .euclidean (Hyperboloid n R))
      (g : RiemannianMetric S) (C : Connection (tangentBundle S)),
      HasProjectionChart S → IsInduced g → IsLeviCivita g C →
        HingeGeometry k g C

end Specs.Geo0701.ModelHinge
