import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.HuiskenTransport
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ProjectedMass

noncomputable section
open scoped Manifold ContDiff Topology InnerProductSpace
open Filter Set MeasureTheory
open IndexGeometry.GEO12.MeanFlow
namespace IndexGeometry.GEO12.ProjectedMass
variable {M : Manifold} {m : ℕ} (P : Geometry.ChartPartition M)
open Geometry
open private volumeSeries from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Integration
open private metric from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.HuiskenTransport
open scoped CompactlySupported

/-- The positive integrands in chartSum cannot be lost to either
nonintegrability on a chart piece or nonsummability over the partition. -/
def chartIntegrable (P : ChartPartition M) (f : M → Ambient m) (g : M → ℝ) : Prop :=
  let w := fun a x => g x * Real.sqrt (inducedGram f x (chartFrame a x)).det
  (∀ i : P.indices, let e := extChartAt M.model (P.center i)
    IntegrableOn (fun z => w (P.center i) (e.symm z)) (e '' P.piece i)) ∧
  Summable (fun i : P.indices =>
    let e := extChartAt M.model (P.center i)
    ∫ z in e '' P.piece i, w (P.center i) (e.symm z))

theorem chartIntegrable_of_continuous (hm : Closed M)
    {f : M → Ambient m} (hf : hypersurface f) {g : M → ℝ} (hg : Continuous g) :
    chartIntegrable P f g := by
  have : CompactSpace M := hm.1
  let G := Transport.metric (metric hf)
  let K := (P202.MetricData.tangentStructure M.presentation).fiberCoordinates
  let u : C_c(M, ℝ) := ⟨⟨g,hg⟩, HasCompactSupport.of_compactSpace _⟩
  let w := fun a x => g x * Real.sqrt (inducedGram f x (chartFrame a x)).det
  have hw : ∀ a x (hx : x ∈ (Atlas.chart M a).source), w a x =
      u x * Real.sqrt (P202.VolumeData.gramMatrix G K (Atlas.chart M a)
        (M.compatible (chart_mem_atlas _ a)) ⟨x,hx⟩).det := by
    intro a x hx
    have eq := Transport.pairing_eq (metric hf)
    unfold Transport.Matches at eq
    simp only [P202.VolumeData.gramMatrix, G, Support.Integration.frameCoords, eq]
    rfl
  have hv := volumeSeries G K P u w hw
  exact ⟨hv.1,hv.2.summable⟩
abbrev Space (m : ℕ) := Fin m → ℝ
abbrev Euc (m : ℕ) := EuclideanSpace ℝ (Fin m)

def planeKernel (x : Space m) :=
  (4 * Real.pi) ^ (-(m : ℝ) / 2) *
    Real.exp (-(1 / 4 : ℝ) * ‖WithLp.toLp 2 x‖ ^ 2)

theorem plane_integral : ∫ y : Space m, planeKernel y = 1 := by
  rw [← (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin m)).integral_comp
    (MeasurableEquiv.toLp 2 (Space m)).symm.measurableEmbedding]
  change (∫ v : Euc m, (4 * Real.pi) ^ (-(m : ℝ) / 2) *
    Real.exp (-(1 / 4 : ℝ) * ‖v‖ ^ 2)) = 1
  rw [integral_const_mul,GaussianFourier.integral_rexp_neg_mul_sq_norm (by norm_num),
    finrank_euclideanSpace_fin, show Real.pi / (1/4) = 4 * Real.pi by ring,neg_div,
    Real.rpow_neg (by positivity), inv_mul_cancel₀ (by positivity)]

theorem plane_nonneg (y : Space m) : 0 ≤ planeKernel y := by
  unfold planeKernel
  positivity

theorem project_weight (T : Ambient m →L[ℝ] Space m)
    (short : ∀ y, ‖WithLp.toLp 2 (T y)‖ ≤ ‖y‖) (x : Ambient m) :
    huiskenKernel 0 0 (-1) x ≤ planeKernel (T x) := by
  simp only [huiskenKernel, planeKernel, sub_zero,zero_sub,neg_neg,mul_one]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) (short x) 2]

lemma proj_diff {f : M → Ambient M.dim} (hf : hypersurface f)
    (T : Ambient M.dim →L[ℝ] Model M) {a : M} {z : Model M}
    (hz : z ∈ (extChartAt M.model a).target) :
    DifferentiableAt ℝ (T ∘ f ∘ (extChartAt M.model a).symm) z := by
  have hb := ModelWithCorners.Boundaryless.of_boundary_eq_empty hf.2.1
  have ht : (extChartAt M.model a).target ∈ 𝓝 z := by
    let e := extChartAt M.model a
    have hs := (extChartAt M.model a).map_target hz
    rw [extChartAt_source] at hs
    rw [← e.right_inv hz]
    exact mem_interior_iff_mem_nhds.mp ((M.model.isInteriorPoint_iff_of_mem_atlas
      (n := ∞) (by simp) (chart_mem_atlas _ a) hs).mp BoundarylessManifold.isInteriorPoint)
  have de := ((contMDiffOn_extChartAt_symm (I := M.model) (n := ∞) a z hz).contMDiffAt
    ht).mdifferentiableAt (by simp)
  exact T.differentiableAt.comp z (mdifferentiableAt_iff_differentiableAt.mp
    ((hf.2.2.1.mdifferentiable (by simp) _).comp z de))

open SmoothManifolds in
lemma piece_meas (i : P.indices) (s : Set M) (hs : @MeasurableSet M (borel M) s)
    (sub : s ⊆ P.piece i) :
    MeasurableSet ((extChartAt M.model (P.center i)) '' s) := by
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let a := P.center i
  let c := Atlas.chart M a
  have hc : s ⊆ c.source := by
    simpa only [extChartAt_source] using sub.trans (P.subordinate i)
  have emb : MeasurableEmbedding (fun x : c.source => (c x.val).val) :=
    (MeasurableEmbedding.subtype_coe (isClosed_modelSet M.dim M.kind).measurableSet).comp
      ((MeasurableEmbedding.subtype_coe c.open_target.measurableSet).comp
        c.toHomeomorphSourceTarget.measurableEmbedding)
  convert emb.measurableSet_image' (measurable_subtype_coe hs :
    MeasurableSet ((Subtype.val : c.source → M) ⁻¹' s)) using 1
  ext z
  exact ⟨fun ⟨x,hx,h⟩ => ⟨⟨x,hc hx⟩,hx,(Support.AtlasComparison.extValue M a x).symm.trans h⟩,
    fun ⟨x,hx,h⟩ => ⟨x.val,hx,(Support.AtlasComparison.extValue M a x.val).trans h⟩⟩

lemma subtract_tail {ι : Type} {d : ℕ} (D S : ι → Set (Space d))
    (w v : ι → Space d → ℝ)
    (hd : ∀ i, MeasurableSet (D i)) (hs : ∀ i, MeasurableSet (S i))
    (sub : ∀ i, S i ⊆ D i)
    (hv : ∀ i z, z ∈ D i → v i z = ((S i)ᶜ).indicator (w i) z)
    (hi : ∀ i, IntegrableOn (w i) (D i))
    (hf : Summable fun i => ∫ z in D i, w i z)
    (nn : ∀ i z, 0 ≤ w i z)
    (U : ι → Set (Space d)) [Countable ι]
    (hu : ∀ i, MeasurableSet (U i)) (dis : Pairwise (Function.onFun Disjoint U))
    (c : ℝ) (hc : 0 ≤ c)
    (bound : ∀ i, (∫ z in S i, w i z) ≤ c * ∫ y in U i, planeKernel y) :
    (∑' i, ∫ z in D i, w i z) - (∑' i, ∫ z in D i, v i z) ≤ c := by
  have hp : Integrable (planeKernel (m := d)) :=
    Integrable.of_integral_ne_zero (by rw [plane_integral]; exact one_ne_zero)
  have hsum := hasSum_integral_iUnion hu dis hp.integrableOn
  have hsmall := Summable.of_nonneg_of_le
    (show ∀ i, 0 ≤ ∫ z in S i, w i z from fun i => integral_nonneg (nn i))
    bound (hsum.summable.mul_left c)
  have tail (i) : (∫ z in D i, v i z) = (∫ z in D i, w i z) - ∫ z in S i, w i z := by
    rw [← setIntegral_sdiff (hs i) (hi i) (sub i)]
    refine (setIntegral_congr_fun (hd i) (fun z hz => hv i z hz)).trans ?_
    rw [setIntegral_indicator (hs i).compl]
    rfl
  simp_rw [tail]
  rw [(hf.hasSum.sub hsmall.hasSum).tsum_eq, sub_sub_cancel]
  refine (hsmall.tsum_le_tsum bound (hsum.summable.mul_left c)).trans ?_
  rw [(hsum.mul_left c).tsum_eq]
  simpa only [plane_integral, mul_one] using mul_le_mul_of_nonneg_left
    (setIntegral_le_integral (s := ⋃ i, U i) hp (Eventually.of_forall plane_nonneg)) hc

theorem mass_bound : Specs.IndexGeometry.GEO12.projectedMassBound := by
  intro M hm P H R ε T f B hf _hR hε short inj area
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let e := fun i => extChartAt M.model (P.center i)
  let D := fun i => e i '' P.piece i
  let A := fun i => P.piece i ∩ f ⁻¹' B
  let S := fun i => e i '' A i
  let φ := fun i => T ∘ f ∘ (e i).symm
  let U := fun i => φ i '' S i
  let g := fun x => huiskenKernel 0 0 (-1) (f x)
  let w := fun i z => g ((e i).symm z) *
    Real.sqrt (inducedGram f ((e i).symm z) (chartFrame (P.center i) ((e i).symm z))).det
  let v := fun i z => if R < ‖f ((e i).symm z)‖ then w i z else 0
  have cf := hf.2.2.1.continuous
  have cg : Continuous g := by
    simp only [g, huiskenKernel, div_eq_mul_inv]
    fun_prop
  have hint := chartIntegrable_of_continuous P hm hf cg
  have sub (i) : S i ⊆ D i := image_mono inter_subset_left
  have ms (i) : MeasurableSet (S i) :=
    piece_meas P i (A i) ((P.borel i).inter (Metric.isClosed_closedBall.measurableSet.preimage
      cf.measurable)) inter_subset_left
  have src (i) {z} (hz : z ∈ S i) : z ∈ (e i).target ∧ (e i).symm z ∈ A i := by
    obtain ⟨x,hx,rfl⟩ := hz
    have h := P.subordinate i hx.1
    exact ⟨(e i).map_source h, by rwa [(e i).left_inv h]⟩
  have dif (i) (z) (hz : z ∈ S i) : DifferentiableAt ℝ (φ i) z :=
    proj_diff hf T (a := P.center i) (src i hz).1
  have one (i) : InjOn (φ i) (S i) := by
    intro z hz y hy he
    exact (e i).symm.injOn (src i hz).1 (src i hy).1
      (inj (src i hz).2.2 (src i hy).2.2 he)
  have mu (i) : MeasurableSet (U i) :=
    (ms i).image_of_continuousOn_injOn (fun z hz => (dif i z hz).continuousAt.continuousWithinAt)
      (one i)
  have dis : Pairwise (Function.onFun Disjoint U) := by
    intro i j hij
    apply disjoint_left.mpr
    rintro _ ⟨z,hz,rfl⟩ ⟨y,hy,he⟩
    have eq := inj (src j hy).2.2 (src i hz).2.2 he
    exact disjoint_left.mp (P.disjoint hij) (src i hz).2.1 (eq ▸ (src j hy).2.1)
  refine subtract_tail D S w v (fun i => piece_meas P i _ (P.borel i) Subset.rfl)
    ms sub ?_ hint.1 hint.2 ?_ U mu dis (1 + ε) (by positivity) ?_
  · intro i z hz
    obtain ⟨x,hx,rfl⟩ := hz
    have h := P.subordinate i hx
    have mem : e i x ∈ S i ↔ ‖f x‖ ≤ R := by
      constructor
      · intro he
        have hy : f ((e i).symm (e i x)) ∈ B := (src i he).2.2
        simpa only [B, (e i).left_inv h, Metric.mem_closedBall, dist_zero_right] using hy
      · intro he
        exact ⟨x, ⟨hx, by simpa only [mem_preimage, B, Metric.mem_closedBall, dist_zero_right]
          using he⟩, rfl⟩
    simp only [v, (e i).left_inv h, indicator, mem_compl_iff, mem, not_le]
  · intro i z
    dsimp [w,g,huiskenKernel]
    positivity
  · intro i
    have dh (z) (hz : z ∈ S i) :
        HasFDerivWithinAt (φ i) (fderiv ℝ (φ i) z) (S i) z :=
      (dif i z hz).hasFDerivAt.hasFDerivWithinAt
    have hp : Integrable (planeKernel (m := M.dim)) :=
      Integrable.of_integral_ne_zero (by rw [plane_integral]; exact one_ne_zero)
    have hi := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
      (ms i) dh (one i) planeKernel).mp hp.integrableOn
    unfold U
    rw [integral_image_eq_integral_abs_det_fderiv_smul volume (ms i) dh (one i) planeKernel,
      ← integral_const_mul]
    apply setIntegral_mono_on ((hint.1 i).mono_set (sub i)) (hi.const_mul _) (ms i)
    intro z hz
    have ha := area _ (src i hz).2.2 (P.center i) (P.subordinate i (src i hz).2.1)
    change _ ≤ (1 + ε) * |(fderiv ℝ (φ i) (e i ((e i).symm z))).det| at ha
    rw [(e i).right_inv (src i hz).1] at ha
    simp only [smul_eq_mul]
    refine (mul_le_mul (project_weight T short (f ((e i).symm z))) ha
      (Real.sqrt_nonneg _) (plane_nonneg _)).trans_eq ?_
    simp only [φ, Function.comp_apply]
    ring

end IndexGeometry.GEO12.ProjectedMass
