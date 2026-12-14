import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.TorsionAndMetric

/-! Torsion and metric compatibility, GEO-07-01 §1.2, following C01.02. -/

set_option autoImplicit false

namespace Geo0701Specs.TorsionMetric

open SmoothManifolds (ModelKind)
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.TangentData SmoothManifolds.BundleData SmoothManifolds.BundleOperationsData
  SmoothManifolds.BundleMetricData SmoothManifolds.SectionExtensionData
  P202.ConnectionData P202.InducedConnectionData P202.TorsionMetricData

universe u v w

abbrev torsionFormulaType : Prop :=
  P202Specs.Geometry.TorsionAndMetric.torsion_formulaType.{u}

abbrev torsionTensorType : Prop :=
  P202Specs.Geometry.TorsionAndMetric.torsion_tensor_exists_uniqueType.{u}

abbrev torsionCoordinatesType : Prop :=
  P202Specs.Geometry.TorsionAndMetric.tangent_tensor_coordinates_smoothType.{u}

abbrev metricTensorType : Prop :=
  P202Specs.Geometry.TorsionAndMetric.metric_tensor_calculusType.{u,v,w}

abbrev tangentMetricTensorType : Prop :=
  P202Specs.Geometry.TorsionAndMetric.tangent_metric_calculusType.{u}

abbrev metricMapType : Prop :=
  P202Specs.Geometry.TorsionAndMetric.metric_map_productType.{u,v,w}

abbrev metricCurveType : Prop :=
  P202Specs.Geometry.TorsionAndMetric.metric_curve_product_c1Type.{u,v,w}

abbrev twoParameterType : Prop :=
  P202Specs.Geometry.TorsionAndMetric.two_parameter_identityType.{u}

/-- The tangent metric is represented by an actual section of the dual of
the tangent tensor square, with the induced connection on both bundles. -/
def inducedMetricType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M}
    (g : P202.MetricData.RiemannianMetric S) (C : Connection (tangentBundle S)),
    let B := tangentBundle S
    ∃ T : TensorBundle B B,
      letI := T.space.topology
      ∃ N : Connection T.space.bundle,
        TensorRule C C T N ∧
        ∃ D : DualBundle T.space.bundle,
          letI := D.space.topology
          ∃ K : Connection D.space.bundle,
            DualRule N D K ∧
            ∃ G : Section D.space.bundle,
              (∀ p, G.val p = metricFunctional B g p) ∧
              (MetricCompatible B C g ↔ ∀ X : Field S, K.cov X G = 0)

/-- The map product rule on the canonical pullback bundle, with the
connection supplied by its defining universal property. -/
def canonicalMetricMapType : Prop :=
  ∀ {n m r : ℕ} {a b : ModelKind} {M L : Type u}
    [TopologicalSpace M] [TopologicalSpace L]
    {S : SmoothManifold n a M} {R : SmoothManifold m b L}
    {ι : Type v} {E : M → Type w}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
    (B : SmoothVectorBundle S r ι E)
    (h : SmoothFiberMetric B) (C : Connection B)
    (_hc : MetricCompatible B C h) (F : L → M) (hF : IsSmoothMap R S F),
    let P := P202.PullbackData.bundle B R F hF
    letI := P.space.topology
    ∃ CP : Connection P.space.bundle,
      P202.PullbackData.IsPullback B C F hF P CP ∧
      ∀ (X : Field R) (s t : Section P.space.bundle) (q : L),
        scalarDerivative R (fun z => h.form (F z) (s.val z) (t.val z)) q (X.val q) =
          h.form (F q) ((CP.cov X s).val q) (t.val q) +
            h.form (F q) (s.val q) ((CP.cov X t).val q)

/-- The two parameter directions can be taken on any domain with an
(s,t) chart. Their pushforwards are sections of the canonical pullback,
with no restriction on the rank of F. -/
def canonicalTwoParameterType : Prop :=
  ∀ {n : ℕ} {a b : ModelKind} {M L : Type u}
    [TopologicalSpace M] [TopologicalSpace L]
    {S : SmoothManifold n a M} {R : SmoothManifold 2 b L}
    (e : ModelChart 2 b L) (he : e ∈ R.smoothStructure.val) (hfull : e.source = Set.univ)
    (C : Connection (tangentBundle S))
    (F : L → M) (hF : IsSmoothMap R S F),
    let B := tangentBundle S
    let P := P202.PullbackData.bundle B R F hF
    letI := P.space.topology
    ∃ τ : TangentTwoTensor S,
      (∀ (X Y : Field S) (p : M),
        τ.val p (X.val p) (Y.val p) = (torsion C X Y).val p) ∧
      ∃ CP : Connection P.space.bundle,
        P202.PullbackData.IsPullback B C F hF P CP ∧
        let ds := fullChartConstantField e he hfull (Pi.single (0 : Fin 2) 1)
        let dt := fullChartConstantField e he hfull (Pi.single (1 : Fin 2) 1)
        ∃ V T : Section P.space.bundle,
          (∀ q, V.val q = SmoothManifolds.differential R S F hF q (ds.val q)) ∧
          (∀ q, T.val q = SmoothManifolds.differential R S F hF q (dt.val q)) ∧
          ∀ q, (CP.cov ds T).val q - (CP.cov dt V).val q =
            τ.val (F q) (V.val q) (T.val q)

end Geo0701Specs.TorsionMetric
