import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.GradientFlow
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.SpacelikeLevels
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.RealProduct

set_option autoImplicit false

namespace Specs.Geo0702.Causal.OrthogonalProduct

open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.MapData
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.ProductData
open _root_.SmoothManifolds.TangentData _root_.SmoothManifolds.MapClassData
open _root_.SmoothManifolds.BundleData _root_.SmoothManifolds.BundleOperationsData
open _root_.SmoothManifolds.MaximalFlowData _root_.SmoothManifolds.VectorFieldData
open _root_.P202.ConnectionData _root_.P202.MetricData
open _root_.Geo0701.PseudoMetricData.Specs (gradientSquare)
open _root_.Geo0701Specs.RealProduct (tangentProjections)
open Specs.Geo0702.Causal.Conventions Specs.Geo0702.Causal.GlobalHyperbolicity
open Specs.Geo0702.Causal.TimeFunctions Specs.Geo0702.Causal.GradientFlow
open Set

universe u

/-- Smoothness of the vertical tensor on the product. Its coefficients in the
product's tangent trivializations depend smoothly on time and space jointly. -/
def SmoothSpatialFamily
    {m : ℕ} {N : Type u} [TopologicalSpace N] (R : SmoothManifold m .euclidean N)
    (P : SmoothManifold (1 + m) .euclidean (ℝ × N))
    (hsnd : IsSmoothMap P R Prod.snd) (h : ℝ → RiemannianMetric R) : Prop :=
  ∀ (i : TangentIndex P) (j k : Fin (1 + m)), SmoothOnBase P
    (fun p =>
      let K := _root_.SmoothManifolds.differential P R Prod.snd hsnd p
      pairing (h p.1) p.2
        (K (((tangentBundle P).trivialization i).symm p (Pi.single j 1)))
        (K (((tangentBundle P).trivialization i).symm p (Pi.single k 1))))
    ((tangentBundle P).baseSet i)

/-- The orthogonal splitting associated with any given Cauchy temporal function. -/
def OrthogonalProduct : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (X : Spacetime S), GloballyHyperbolic X →
    ∀ (T : GlobalSmooth S), IsTemporalFunction X T → HasCauchyRange X T.val →
    let L := T.val ⁻¹' {0}
    ∃ (R : SmoothManifold (n - 1) .euclidean L), IsSmoothEmbedding R S Subtype.val ∧
    ∃ (A : SmoothManifold 1 .euclidean ℝ) (e : ModelChart 1 .euclidean ℝ),
      e ∈ A.smoothStructure.val ∧ e.source = univ ∧ (∀ s, (e s).val 0 = s) ∧
    ∃ (C : ProductCoordinates 1 .euclidean (n - 1) .euclidean .euclidean)
      (P : SmoothManifold (1 + (n - 1)) .euclidean (ℝ × L)),
      P.smoothStructure.val = maximalExtension ⊤
        (productAtlas C A.smoothStructure.val R.smoothStructure.val) ∧
    ∃ (V : SmoothField (tangentStructure S)) (F : CurveFamily M),
      V.val = normalizedGradient X T ∧ IsMaximalFamily V F ∧
      (∀ p, (F.interval p).carrier = univ) ∧
    ∃ (Φ : Diffeomorph P.smoothStructure.val S.smoothStructure.val),
      (∀ z, Φ.toEquiv z = F.curve z.2.val z.1) ∧
      (∀ p, (Φ.toEquiv.symm p).1 = T.val p ∧
        (Φ.toEquiv.symm p).2.val = F.curve p (-T.val p)) ∧
      (∀ z, T.val (Φ.toEquiv z) = z.1) ∧
    ∃ (hsnd : IsSmoothMap P R Prod.snd) (β : GlobalSmooth P)
      (h : ℝ → RiemannianMetric R),
      SmoothSpatialFamily R P hsnd h ∧
      ∀ z : ℝ × L,
        let p := Φ.toEquiv z
        let D := _root_.SmoothManifolds.differential P S Φ.toEquiv Φ.contDiff_toFun z
        let E := tangentProjections R P hsnd z
        (Function.Bijective E) ∧
        β.val z = (-gradientSquare X.metric.toPseudoMetric T p)⁻¹ ∧ 0 < β.val z ∧
        (∀ v, E v = (1, 0) → D v = V.val p) ∧
        (∀ v, (E v).1 = 0 →
          D v ∈ LinearMap.ker (Geo0701.PseudoMetricData.Specs.differential T p)) ∧
        ∀ v w, X.metric.toPseudoMetric.form p (D v) (D w) =
          -β.val z * (E v).1 * (E w).1 +
            pairing (h z.1) z.2 (E v).2 (E w).2

end Specs.Geo0702.Causal.OrthogonalProduct
