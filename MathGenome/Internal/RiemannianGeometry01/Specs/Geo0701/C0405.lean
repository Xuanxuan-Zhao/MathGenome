import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.ModelTriangle

set_option autoImplicit false

namespace Specs.Geo0701.C0405

open Set SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.MetricData P202.ConnectionData P202.LeviCivitaData P202.CurvatureData
  P202.CompletenessData P202.CompleteExponentialData P202.SpaceFormData
  P202.HyperboloidData P202.ModelPolarData P202.ConstantCurvaturePolarData
open TriangleData

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} {g : RiemannianMetric S}
    {C : Connection (tangentBundle S)}

/-- A matching triangle exists, and the comparisons hold for every choice of
matching model triangle. The angle indexed by `i` is at vertex `i + 1`. -/
def OnModel {N : Type} [TopologicalSpace N]
    {S' : SmoothManifold 2 .euclidean N} (g' : RiemannianMetric S')
    (C' : Connection (tangentBundle S')) (T : Triangle g C) : Prop :=
  (∃ T' : Triangle g' C', Matches T T') ∧
  ∀ T' : Triangle g' C', Matches T T' →
    (∀ (i : Fin 3) (t : ℝ), t ∈ Icc 0 (T.side i).length →
      let d := lengthDistance g (T.vertex (i + 2)) ((T.side i).point t)
      let d' := lengthDistance g' (T'.vertex (i + 2)) ((T'.side i).point t)
      d' ≤ d ∧ (t = 0 ∨ t = (T.side i).length → d' = d)) ∧
    ∀ i : Fin 3,
      let s := (T.side i).reverse
      let r := T.side (i + 1)
      let s' := (T'.side i).reverse
      let r' := T'.side (i + 1)
      ∀ (hs : 0 < s.length) (hr : 0 < r.length),
        ∃ (hs' : 0 < s'.length) (hr' : 0 < r'.length),
        let β := includedAngle s' r' hs' hr'
        let e := lengthDistance g' (T'.vertex i) (T'.vertex ((i + 1) + 1))
        β ≤ includedAngle s r hs hr ∧
          (e = |s'.length - r'.length| → β = 0) ∧
          (e = s'.length + r'.length → β = Real.pi)

/-- Toponogov comparison on the standard complete simply connected model
surfaces, with the strict perimeter restriction only in positive curvature. -/
def toponogovType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M],
    2 ≤ n →
    ∀ {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S),
      LengthMetricComplete g →
      ∀ (C : Connection (tangentBundle S)), IsLeviCivita g C →
      ∀ (R : CurvatureTensor S), RepresentsCurvature C R →
      ∀ (k : ℝ),
        (∀ (x : M) (X Y : TangentSpace S x) (h : LinearIndependent ℝ ![X, Y]),
          k ≤ sectionalCurvature g R x X Y h) →
        ∀ (T : Triangle g C), (0 < k → T.perimeter < 2 * (Real.pi / Real.sqrt k)) →
          (k = 0 → ∃ G : EuclideanModel 2, G.Conclusion ∧ OnModel G.metric G.connection T) ∧
          (0 < k → ∃ (A : EuclideanModel 3) (B : SphericalModel 2 (Real.sqrt k)⁻¹ A),
            B.Conclusion ∧
            (∃ R' : CurvatureTensor B.manifold,
              RepresentsCurvature B.connection R' ∧ ConstantSectional B.metric R' k) ∧
            OnModel B.metric B.connection T) ∧
          (k < 0 → ∃ (S' : SmoothManifold 2 .euclidean (Hyperboloid 2 (Real.sqrt (-k))⁻¹))
            (g' : RiemannianMetric S') (C' : Connection (tangentBundle S')),
            HasProjectionChart S' ∧ IsInduced g' ∧ IsLeviCivita g' C' ∧
            ConnectedSpace (Hyperboloid 2 (Real.sqrt (-k))⁻¹) ∧
            SimplyConnectedSpace (Hyperboloid 2 (Real.sqrt (-k))⁻¹) ∧
            LengthMetricComplete g' ∧
            (∃ R' : CurvatureTensor S', RepresentsCurvature C' R' ∧ ConstantSectional g' R' k) ∧
            OnModel g' C' T)

end Specs.Geo0701.C0405
