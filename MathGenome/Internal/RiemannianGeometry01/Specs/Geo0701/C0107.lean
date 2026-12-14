import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.ConvexNormalNeighborhoods

set_option autoImplicit false

namespace Specs.Geo0701.C0107

open SmoothManifolds.ModelData SmoothManifolds.AtlasData
  SmoothManifolds.TangentData SmoothManifolds.MaximalFlowData
open P202.MetricData P202.ConnectionData P202.GeodesicData P202.LeviCivitaData
  P202.ExponentialData P202.GaussData P202.CurveData P202.DistanceData
  P202.NormalMinimalityData P202.ConvexNormalData
open Set
open scoped Topology

universe u

/-- Gauss's formula, centered global radial minimality, a uniform local
exponential inverse, and arbitrarily small convex normal neighborhoods.
The Levi-Civita connection and its maximal geodesic family are supplied
for the given metric. -/
def gaussNormalType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n .euclidean M) (g : RiemannianMetric S),
    ∃ (C : Connection (tangentBundle S)) (F : CurveFamily (Phase S)),
      IsLeviCivita g C ∧ IsMaximalFamily S C F ∧
      (∀ (p : M) (v : TangentSpace S p),
        (⟨p, v⟩ : Phase S) ∈ exponentialDomain F →
        ∀ (e : ModelChart n .euclidean M) (he : e ∈ S.smoothStructure.val)
          (hp : p ∈ e.source)
          (d : ModelChart n .euclidean M) (hd : d ∈ S.smoothStructure.val)
          (hq : fiberExponential F p v ∈ d.source) (w : TangentSpace S p),
          let L := fiberDifferential F p v e he hp d hd hq
          pairing g (fiberExponential F p v) (L v) (L w) = pairing g p v w) ∧
      (∀ p : M, ∃ (E : TangentSpace S p ≃ₗ[ℝ] Euclidean n)
          (r₀ R : ℝ) (d : ModelChart n .euclidean M),
        IsOrthonormalCoordinates g p E ∧ 0 < r₀ ∧ r₀ < R ∧
        IsNormalChart g F p E R d ∧
        ∀ v : TangentSpace S p, tangentNorm g p v < r₀ →
          (∃ γ : PiecewiseC1Curve S 0 1,
            γ 0 = p ∧ γ 1 = fiberExponential F p v ∧
            EqOn γ (fun t => fiberExponential F p (t • v)) (Icc 0 1) ∧
            EqOn γ (fun t => (F.curve ⟨p, v⟩ t).1) (Icc 0 1) ∧
            IsGeodesicOn S C (Icc 0 1) (F.curve ⟨p, v⟩) ∧
            length g γ = tangentNorm g p v) ∧
          (∃ hq : fiberExponential F p v ∈ connectedComponent p,
            componentDistance g p ⟨p, mem_connectedComponent⟩
              ⟨fiberExponential F p v, hq⟩ = tangentNorm g p v) ∧
          ∀ {a b : ℝ} (γ : PiecewiseC1Curve S a b),
            γ a = p → γ b = fiberExponential F p v →
            tangentNorm g p v ≤ length g γ ∧
            (length g γ = tangentNorm g p v →
              RadialParametrization g F p v a b γ ∧
              γ '' Icc a b =
                (fun t : ℝ => fiberExponential F p (t • v)) '' Icc 0 1 ∧
              (fiberExponential F p v = p → ∀ t ∈ Icc a b, γ t = p))) ∧
      (∀ p : M, UniformExponentialInverse S g F p) ∧
      (∀ (p : M) (O : Set M), O ∈ 𝓝 p →
        ∃ U : Set M, U ⊆ O ∧ IsConvexNormalNeighborhood S g C p U)

end Specs.Geo0701.C0107
