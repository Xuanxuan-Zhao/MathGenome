import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.SignatureDensity
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Integration
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.MetricTransport
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Batteries.Tactic.OpenPrivate

noncomputable section
open scoped Manifold ContDiff
open MeasureTheory SmoothManifolds P202.Geometry.RiemannianVolume
namespace IndexGeometry.GEO12.SignatureTrace
open Geometry
open private measure_chart_local chartWeight chartEmbedding chartEmbedding_measurableEmbedding
  from MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.RiemannianVolume
variable {M : Manifold}
set_option maxHeartbeats 1200000

private theorem gram_pos (g : RiemannianMetric M) (x : M) (b : Frame M x) :
    0 < (gram g x b).det :=
  (MetricVolumeResults.bilinear_gram_posDef (g.g x) (g.symm x) (g.positive x) b).det_pos

/-- The square root changes the squared determinant factor to an absolute determinant. -/
private def density (g : RiemannianMetric M) : PositiveDensity M where
  value := volumeDensity g
  positive x b := Real.sqrt_pos.mpr (gram_pos g x b)
  change x b c := by
    have eq (u : Frame M x) : gram g x u = LinearMap.BilinForm.toMatrix u (g.g x) := by
      ext i j : 1
      exact (LinearMap.BilinForm.toMatrix_apply u (g.g x) i j).symm
    have h : (b.toMatrix c).transpose * gram g x b * b.toMatrix c = gram g x c := by
      rw [eq, eq]
      exact
        LinearMap.BilinForm.toMatrix_mul_basis_toMatrix b c (g.g x)
    unfold volumeDensity
    rw [← h, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
      mul_right_comm, ← sq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
  smooth U ho b hb := by
    intro x hx
    have hd : ContMDiffAt M.model 𝓘(ℝ, ℝ) ∞ (fun y => (gram g y (b y)).det) x := by
      simp only [Matrix.det_apply']
      exact ContMDiffAt.sum fun σ _ => contMDiffAt_const.mul (ContMDiffAt.prod fun i _ =>
        (g.smooth U ho _ _ (hb (σ i)) (hb i)).contMDiffAt (ho.mem_nhds hx))
    exact ((Real.contDiffAt_sqrt (n := ∞) (gram_pos g x (b x)).ne').contMDiffAt.comp x hd).contMDiffWithinAt

/- The columns of the change from the point basis to the chart basis are
those of the tangent transition. The inverse trivialization gives the coordinate fields. -/
set_option backward.isDefEq.respectTransparency false in
private theorem chart_eq (d : PositiveDensity M) (a x : M) (hx : x ∈ chartDomain a) :
    Sobolev.rho d a x = d.value x (chartBasis a x) ∧
    ⇑(chartBasis a x) = chartFrame a x := by
  let t := trivializationAt (Model M) (TangentSpace M.model) a
  have ha : x ∈ (Atlas.chart M a).source := by rwa [chartDomain, extChartAt_source] at hx
  have ht : x ∈ t.baseSet := ha
  let e := t.continuousLinearEquivAt ℝ x ht
  have he (v : Tangent M x) : e v = components a x v := by
    unfold components
    rw [← TangentBundle.continuousLinearMapAt_trivializationAt ha]
    exact (Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ t ht v).symm
  have hb : chartBasis a x = (Pi.basisFun ℝ (Fin M.dim)).map e.symm.toLinearEquiv := by
    unfold chartBasis
    rw [dite_eq_left ht]
  constructor
  · let D := tangentCoordChange M.model x a x
    let b : Frame M x := Pi.basisFun ℝ (Fin M.dim)
    have hm : (chartBasis a x).toMatrix b = LinearMap.toMatrix' D.toLinearMap := by
      ext i j : 1
      rw [hb, Module.Basis.toMatrix_apply, Module.Basis.map_repr, LinearMap.toMatrix'_apply]
      simp only [LinearEquiv.trans_apply, Pi.basisFun_repr]
      have hh : t.continuousLinearMapAt ℝ x = D :=
        TangentBundle.continuousLinearMapAt_trivializationAt_eq_core ha
      have hv : e (b j) = D (b j) := by
        exact (Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ t ht (b j)).symm.trans
          (congrArg (fun f => f (b j)) hh)
      have hj : (Pi.basisFun ℝ (Fin M.dim)) j = Pi.single j 1 := Pi.basisFun_apply _ _ _
      exact congrFun (hv.trans (congrArg D hj)) i
    have h := d.change x (chartBasis a x) b
    rw [hm, LinearMap.det_toMatrix'] at h
    have hn : |D.toLinearMap.det| ≠ 0 := fun hz =>
      (d.positive x b).ne' (by rw [h, hz, zero_mul])
    exact (div_eq_iff hn).mpr (h.trans (mul_comm _ _))
  · funext i
    rw [hb, Module.Basis.map_apply]
    apply e.injective
    change e (e.symm _) = _
    rw [ContinuousLinearEquiv.apply_symm_apply, he]
    symm
    unfold components chartFrame Geometry.extend
    refine ((isInvertible_mfderiv_extChartAt hx).inverse_apply_eq.mp rfl).symm.trans ?_
    rw [components, mfderiv_extChartAt_self]
    rfl

private theorem push_weight {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    {f : A → B} (hf : MeasurableEmbedding f) (ν : Measure B)
    (w : A → ENNReal) (v : B → ENNReal) (h : ∀ x, v (f x) = w x) :
    Measure.map f ((ν.comap f).withDensity w) =
      (ν.restrict (Set.range f)).withDensity v := by
  ext s hs
  rw [hf.map_apply, withDensity_apply _ (hf.measurable hs), withDensity_apply _ hs,
    ← hf.map_comap, Measure.restrict_map hf.measurable hs, hf.lintegral_map]
  simp only [h]

private theorem weights (g : RiemannianMetric M) (a x : M) (hx : x ∈ chartDomain a) :
    Sobolev.rho (density g) a x = Integration.weight g a x ∧
    (density g).value x (chartBasis a x) = Integration.weight g a x := by
  obtain ⟨hr, hb⟩ := chart_eq (density g) a x hx
  rw [hr, and_self]
  change Real.sqrt (gram g x (chartBasis a x)).det = _
  unfold gram
  rw [hb]
  rfl

local instance baseMeas (M : Manifold) : MeasurableSpace M := borel M
local instance baseBorel (M : Manifold) : BorelSpace M := ⟨rfl⟩

/-- Push the local formula for the transported metric through the chart embedding.
Its range is exactly the extended chart target. -/
private theorem measure_exists (g : RiemannianMetric M) :
    Nonempty (Sobolev.DensityMeasure (density g)) := by
  let G := Transport.metric g
  obtain ⟨μ,hμ,_⟩ := measure_representation_exists G
  have : μ.Regular := hμ.1
  refine ⟨⟨μ, fun a => ?_⟩⟩
  let c := Atlas.chart M a
  let e := extChartAt M.model a
  let K := (P202.MetricData.tangentStructure M.presentation).fiberCoordinates
  have hc := M.compatible (chart_mem_atlas _ a)
  have he (x : c.source) : e x.val = chartEmbedding c x :=
    Support.AtlasComparison.extValue M a x.val
  have hs : e.source = c.source := extChartAt_source M.model a
  have ht : e.target = Set.range (chartEmbedding c) := by
    ext y
    constructor
    · intro hy
      refine ⟨⟨e.symm y, hs ▸ e.map_target hy⟩, ?_⟩
      rw [← he]
      exact e.right_inv hy
    · rintro ⟨x,rfl⟩
      rw [← he]
      exact e.map_source (hs.symm ▸ x.property)
  have hcoe := MeasurableEmbedding.subtype_coe c.open_source.measurableSet
  have hEmb := chartEmbedding_measurableEmbedding c
  have hcomp : (⇑e ∘ (Subtype.val : c.source → M)) = chartEmbedding c := funext he
  have hm : AEMeasurable e ((μ.comap (Subtype.val : c.source → M)).map Subtype.val) :=
    hcoe.aemeasurable_map_iff.mpr (hcomp.symm ▸ hEmb.measurable.aemeasurable)
  unfold Sobolev.chart
  rw [hs, ht, ← map_comap_subtype_coe c.open_source.measurableSet μ,
      hm.map_map_of_aemeasurable hcoe.measurable.aemeasurable, hcomp,
      measure_chart_local G μ hμ.2.2 K c hc]
  apply push_weight hEmb
  intro x
  have hx : x.val ∈ e.source := hs.symm ▸ x.property
  rw [← he, e.left_inv hx, weights g a x.val hx |>.1]
  unfold chartWeight
  rw [(density_coordinates G K c hc x).1]
  have hp : Integration.SameMetric g G := Transport.pairing_eq g
  unfold Integration.weight P202.VolumeData.gramMatrix
  unfold Integration.SameMetric at hp
  dsimp only [c]
  simp only [Support.Integration.frameCoords, hp]

theorem riemannian_density : Specs.IndexGeometry.GEO12.SignatureTrace.riemannian_density := by
  intro M _ g
  exact ⟨density g, fun _ _ => rfl, measure_exists g, weights g⟩

end IndexGeometry.GEO12.SignatureTrace
