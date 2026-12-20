import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.OrthogonalProduct

set_option autoImplicit false

namespace Specs.Geo0702.Causal.TemporalSplitting

open SmoothManifolds.AtlasData SmoothManifolds.MapData SmoothManifolds.ModelData
open SmoothManifolds.ProductData SmoothManifolds.TangentData SmoothManifolds.MapClassData
open SmoothManifolds.VectorFieldData SmoothManifolds.MaximalFlowData
open P202.ConnectionData P202.MetricData
open Geo0701.PseudoMetricData.Specs (gradientSquare)
open Geo0701Specs.RealProduct (tangentProjections)
open Specs.Geo0702.Causal.Conventions Specs.Geo0702.Causal.GlobalHyperbolicity
open Specs.Geo0702.Causal.TimeFunctions Specs.Geo0702.Causal.GradientFlow
open Specs.Geo0702.Causal.OrthogonalProduct (SmoothSpatialFamily)
open Set

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}

/-- Spacelikeness of an embedded level with its inherited topology. -/
def IsSpacelikeLevel (X : Spacetime S) (T : GlobalSmooth S) (s : ℝ)
    (R : SmoothManifold (n - 1) .euclidean (T.val ⁻¹' {s})) : Prop :=
  ∃ hι : IsSmoothEmbedding R S Subtype.val, ∀ x : T.val ⁻¹' {s},
    let K := SmoothManifolds.differential R S Subtype.val hι.1 x
    LinearMap.range K = LinearMap.ker (Geo0701.PseudoMetricData.Specs.differential T x.val) ∧
    ∀ v : TangentSpace R x, v ≠ 0 → 0 < X.metric.toPseudoMetric.form x.val (K v) (K v)

/-- D02.13. A single Cauchy temporal function gives all spacelike Cauchy levels
and the orthogonal product based on its zero level. -/
def CauchyTemporalSplitting : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (X : Spacetime S), GloballyHyperbolic X →
    ∃ T : GlobalSmooth S, IsCauchyTemporalFunction X T ∧
      (∀ s : ℝ, (T.val ⁻¹' {s}).Nonempty ∧ IsCauchySlice X (T.val ⁻¹' {s}) ∧
        ∃ R : SmoothManifold (n - 1) .euclidean (T.val ⁻¹' {s}), IsSpacelikeLevel X T s R) ∧
      let L := T.val ⁻¹' {0}
      ∃ R : SmoothManifold (n - 1) .euclidean L, IsSpacelikeLevel X T 0 R ∧
      ∃ (A : SmoothManifold 1 .euclidean ℝ) (e : ModelChart 1 .euclidean ℝ),
        e ∈ A.smoothStructure.val ∧ e.source = univ ∧ (∀ s, (e s).val 0 = s) ∧
      ∃ (C : ProductCoordinates 1 .euclidean (n - 1) .euclidean .euclidean)
        (P : SmoothManifold (1 + (n - 1)) .euclidean (ℝ × L)),
        P.smoothStructure.val = maximalExtension ⊤
          (productAtlas C A.smoothStructure.val R.smoothStructure.val) ∧
      ∃ (V : SmoothField (tangentStructure S)) (F : CurveFamily M),
        V.val = normalizedGradient X T ∧ IsMaximalFamily V F ∧
        (∀ p, (F.interval p).carrier = univ) ∧
      ∃ Φ : Diffeomorph P.smoothStructure.val S.smoothStructure.val,
        (∀ z, Φ.toEquiv z = F.curve z.2.val z.1) ∧
        (∀ z, T.val (Φ.toEquiv z) = z.1) ∧
      ∃ (hsnd : IsSmoothMap P R Prod.snd) (β : GlobalSmooth P)
        (h : ℝ → RiemannianMetric R),
        SmoothSpatialFamily R P hsnd h ∧
        ∀ z : ℝ × L,
          let p := Φ.toEquiv z
          let D := SmoothManifolds.differential P S Φ.toEquiv Φ.contDiff_toFun z
          let E := tangentProjections R P hsnd z
          Function.Bijective E ∧
          β.val z = (-gradientSquare X.metric.toPseudoMetric T p)⁻¹ ∧ 0 < β.val z ∧
          ∀ v w, X.metric.toPseudoMetric.form p (D v) (D w) =
            -β.val z * (E v).1 * (E w).1 + pairing (h z.1) z.2 (E v).2 (E w).2

end Specs.Geo0702.Causal.TemporalSplitting
