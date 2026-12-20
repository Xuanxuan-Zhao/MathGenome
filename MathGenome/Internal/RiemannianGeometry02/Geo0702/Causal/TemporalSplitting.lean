import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.TemporalSplitting
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.ContinuousTime
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.TemporalSum
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.OrthogonalProduct
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false

namespace Geo0702.Causal.TemporalSplitting

open SmoothManifolds.AtlasData SmoothManifolds.TangentData SmoothManifolds.MapClassData
open Geo0701.PseudoMetricData.Specs (gradient)
open Specs.Geo0702.Causal.TimeFunctions Specs.Geo0702.Causal.TemporalSplitting
open P202.ConnectionData (scalarDerivative)
open Set

open private level_tangent temporal_gradient_timelike from MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.SpacelikeLevels

universe u

private theorem spacelike_level_of_embedding
    {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (X : Spacetime S) (T : GlobalSmooth S) (hT : IsTemporalFunction X T) (s : ℝ)
    (R : SmoothManifold (n - 1) .euclidean (T.val ⁻¹' {s}))
    (hι : IsSmoothEmbedding R S Subtype.val) : IsSpacelikeLevel X T s R := by
  refine ⟨hι, fun x => ?_⟩
  let p := x.val
  let g := X.metric.toPseudoMetric
  let G := gradient g T p
  let K := SmoothManifolds.differential R S Subtype.val hι.1 x
  have hG : IsTimelike g G := temporal_gradient_timelike X T hT p
  have hsurj : Function.Surjective (scalarDerivative S T.val p) := by
    intro r
    refine ⟨(r / g.form p G G) • G, ?_⟩
    rw [map_smul]
    change r / g.form p G G * Geo0701.PseudoMetricData.Specs.differential T p G = r
    rw [← Geo0701.PseudoMetricData.gradient_pairing, div_mul_cancel₀ _ hG.2.ne]
  obtain ⟨hK, hrange⟩ := level_tangent T s R hι x hsurj
  refine ⟨hrange, fun v hv => ?_⟩
  apply ConeAlgebra.timelikeOrthogonalPositive p G (K v) hG
  · intro hz
    exact hv (hK (hz.trans K.map_zero.symm))
  · rw [Geo0701.PseudoMetricData.gradient_pairing]
    have hmem : K v ∈ LinearMap.ker (scalarDerivative S T.val p) := by
      rw [← hrange]
      exact LinearMap.mem_range_self K v
    exact LinearMap.mem_ker.mp hmem

theorem cauchy_temporal_splitting : CauchyTemporalSplitting.{u} := by
  intro n M _ S X hX
  obtain ⟨μ, _, _, ht⟩ := ContinuousTime.existsVolumeCauchyTime X hX
  obtain ⟨T, hT⟩ := TemporalSum.existsCauchyTemporalOfCauchyTime X hX _ ht
  have hLevels := spacelike_cauchy_levels X hX T hT.1 hT.2.2
  have hProduct := orthogonal_product X hX T hT.1 hT.2.2
  refine ⟨T, hT, ?_, ?_⟩
  · intro s
    obtain ⟨hNonempty, hCauchy, R, hι, hGeometry⟩ := hLevels s
    refine ⟨hNonempty X.connected.toNonempty, hCauchy, R, hι, fun x => ?_⟩
    obtain ⟨_, hrange, _, hpositive⟩ := hGeometry x
    exact ⟨hrange, hpositive⟩
  · obtain ⟨R, hι, A, e, he, heSource, heCoord, C, P, hP, V, F, hV, hF, hFull,
      Φ, hΦ, _, hTime, hsnd, β, h, hSmooth, hMetric⟩ := hProduct
    refine ⟨R, spacelike_level_of_embedding X T hT.1 0 R hι, A, e, he, heSource, heCoord,
      C, P, hP, V, F, hV, hF, hFull, Φ, hΦ, hTime, hsnd, β, h, hSmooth, fun z => ?_⟩
    obtain ⟨hE, hβ, hβpos, _, _, hIdentity⟩ := hMetric z
    exact ⟨hE, hβ, hβpos, hIdentity⟩

end Geo0702.Causal.TemporalSplitting
