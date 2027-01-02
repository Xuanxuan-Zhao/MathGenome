import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.KernelData
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.MetricTransport
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.HeatSpectrum
import Mathlib.MeasureTheory.Integral.PeakFunction
import Mathlib.Geometry.Manifold.Riemannian.PathELength

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal Manifold ContDiff
namespace IndexGeometry.GEO12.KernelData
open RicciFlow Geometry Sobolev.Scale
local instance (M : Manifold) : MeasurableSpace M := borel M
local instance (M : Manifold) : BorelSpace M := ⟨rfl⟩
set_option maxHeartbeats 1200000

theorem positive : positiveType := by
  intro M hM g V U hU hne
  obtain ⟨a,ha⟩ := hne
  let c := openChart hM a
  let W := c.target ∩ c.symm ⁻¹' U
  have hw : IsOpen W := c.continuousOn_symm.isOpen_inter_preimage c.open_target hU
  have hs : a ∈ c.source := mem_extChartAt_source a
  have hp : 0 < volume W := hw.measure_pos volume ⟨c a,c.map_source hs,by
    rw [mem_preimage,c.left_inv hs]; exact ha⟩
  let r := fun y => ENNReal.ofReal (Sobolev.rho V.density a (c.symm y))
  have he : Measure.map c (V.measure.μ.restrict c.source) =
      (volume.restrict c.target).withDensity r := V.measure.formula a
  have hm := c.continuousOn.aemeasurable (μ := V.measure.μ) c.open_source.measurableSet
  apply lt_of_lt_of_le (b := Measure.map c (V.measure.μ.restrict c.source) W)
  · rw [he, withDensity_apply _ hw.measurableSet, Measure.restrict_restrict hw.measurableSet,
      inter_eq_left.mpr (show W ⊆ c.target from inter_subset_left)]
    have hr : ContinuousOn r W := (ENNReal.continuous_ofReal.comp_continuousOn
      ((rho_smooth V.density a).continuousOn.comp c.continuousOn_symm c.mapsTo_symm)).mono
        inter_subset_left
    rw [pos_iff_ne_zero, Ne, lintegral_eq_zero_iff' (hr.aemeasurable hw.measurableSet)]
    intro hz
    have : NeZero (volume.restrict W) := ⟨by simpa using hp.ne'⟩
    obtain ⟨y,hy,hy'⟩ := (hz.and (ae_restrict_mem hw.measurableSet)).exists
    exact (ENNReal.ofReal_pos.mpr (rho_pos V.density a (c.map_target hy'.1))).ne' hy
  · rw [Measure.map_apply_of_aemeasurable hm hw.measurableSet,
      Measure.restrict_apply' c.open_source.measurableSet]
    apply measure_mono
    intro x hx
    simpa only [mem_preimage,c.left_inv hx.2] using hx.1.2

theorem approximation : approximationType := by
  intro M hM g V q
  let _ : CompactSpace M := hM.1
  let _ := Heat.Spectrum.finiteDensity hM V.measure
  obtain ⟨b,_,hb⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := M.model) q).exists_antitone_subbasis
  let m (i : ℕ) := ∫ x, b i x ∂V.measure.μ
  have hp (i) : 0 < m i :=
    (integral_pos_iff_support_of_nonneg (fun _ => (b i).nonneg)
      ((b i).continuous.integrable_of_hasCompactSupport (b i).hasCompactSupport)).mpr
        (positive hM V _ (b i).isOpen_support (b i).nonempty_support)
  let u (i : ℕ) (x : M) := (m i)⁻¹ * b i x
  have hu (i) : ScalarOn M univ (u i) :=
    (contMDiff_const.mul (b i).contMDiff).contMDiffOn
  have hn (i x) : 0 ≤ u i x := mul_nonneg (inv_nonneg.mpr (hp i).le) (b i).nonneg
  have hi (i) : (∫ x, u i x ∂V.measure.μ) = 1 :=
    (integral_const_mul _ _).trans (inv_mul_cancel₀ (hp i).ne')
  refine ⟨u,fun i => ⟨hu i,hn i,hi i⟩,fun φ hφ => ?_⟩
  have hc := continuousOn_univ.mp hφ.continuousOn
  have hl : ∀ U : Set M, IsOpen U → q ∈ U → TendstoUniformlyOn u 0 atTop Uᶜ := by
    intro U ho hq
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε he
    filter_upwards [hb.eventually_subset (ho.mem_nhds hq)] with i hsub x hx
    have hz : b i x = 0 := not_ne_iff.mp fun h => hx (hsub (subset_tsupport _ h))
    simpa [u,hz] using he
  have hl' := tendsto_integral_peak_smul_of_integrable_of_tendsto
    (μ := V.measure.μ) MeasurableSet.univ (univ_mem : univ ∈ 𝓝 q) (measure_ne_top _ _)
    (Eventually.of_forall hn) hl (by simp [hi])
    (Eventually.of_forall fun i => (continuousOn_univ.mp (hu i).continuousOn).aestronglyMeasurable)
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) (hc.tendsto q)
  simpa only [smul_eq_mul,mul_comm] using hl'

set_option backward.isDefEq.respectTransparency false
variable {M : Manifold}
open _root_.Manifold
/-- Use the metric speed as the tangent extended norm to compare both infima. -/
private lemma triangle (g : RiemannianMetric M) (x y z : M) :
    distance g x z ≤ distance g x y + distance g z y := by
  let e : ∀ a : M, ENorm (TangentSpace M.model a) :=
    fun a => ⟨fun v => ENNReal.ofReal (Real.sqrt (g.g a v v))⟩
  have hs : ∀ a : M, ENormSMulClass ℝ (TangentSpace M.model a) := by
    intro a
    constructor
    intro c v
    change ENNReal.ofReal (Real.sqrt (g.g a (c • v) (c • v))) =
      ‖c‖ₑ * ENNReal.ofReal (Real.sqrt (g.g a v v))
    simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,← mul_assoc,← sq,
      Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, Real.enorm_eq_ofReal_abs,
      ENNReal.ofReal_mul (abs_nonneg c)]
  have he (a b : M) : distance g a b = riemannianEDist M.model a b := by
    apply le_antisymm
    · apply le_of_forall_gt
      intro r hr
      obtain ⟨γ,ha,hb,hc,hl⟩ := exists_lt_of_riemannianEDist_lt hr
      rw [pathELength_eq_lintegral_mfderivWithin_Icc] at hl
      apply lt_of_le_of_lt _ hl
      unfold distance
      apply iInf_le_of_le γ
      apply iInf_le_of_le hc
      apply iInf_le_of_le ha
      exact iInf_le_of_le hb le_rfl
    · refine le_iInf fun γ => le_iInf fun hc => le_iInf fun ha => le_iInf fun hb => ?_
      have h := riemannianEDist_le_pathELength hc ha hb zero_le_one
      rw [pathELength_eq_lintegral_mfderivWithin_Icc] at h
      exact h
  rw [he,he,he,riemannianEDist_comm (x := z)]
  exact riemannianEDist_triangle

/-- Control the coordinate metric by its operator norm near the chart center. -/
private lemma metricBound (g : RiemannianMetric M) (q : M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x in 𝓝 q, ∀ v : Tangent M x,
      Real.sqrt (g.g x v v) ≤ C * ‖components q x v‖ := by
  let L (x : M) : Model M →ₗ[ℝ] Tangent M x :=
    (mfderiv M.model 𝓘(ℝ, Model M) (extChartAt M.model q) x).inverse.toLinearMap
  let B (x : M) : Model M →L[ℝ] Model M →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp
      ((g.g x).compl₁₂ (L x) (L x)))
  have he (u : Model M) : VectorFieldOn M (extChartAt M.model q).source (fun x => L x u) := by
    have h := Transport.Native.extend_smooth q u
    unfold Geometry.extend components at h
    rw [mfderiv_extChartAt_self] at h
    exact h
  have hb : ContinuousAt B q := by
    rw [continuousAt_clm_apply]
    intro v
    rw [continuousAt_clm_apply]
    intro w
    exact (g.smooth _ (isOpen_extChartAt_source q) _ _ (he v) (he w)).continuousOn.continuousAt
      ((isOpen_extChartAt_source q).mem_nhds (mem_extChartAt_source q))
  refine ⟨Real.sqrt (‖B q‖ + 1),Real.sqrt_nonneg _,?_⟩
  have hn : Tendsto (fun x => ‖B x‖) (𝓝 q) (𝓝 ‖B q‖) := by
    exact Tendsto.norm (E := Model M →L[ℝ] Model M →L[ℝ] ℝ) (f := B) (a := B q) hb
  filter_upwards [hn.eventually (gt_mem_nhds (lt_add_one _)),
    (isOpen_extChartAt_source (I := M.model) q).mem_nhds (mem_extChartAt_source q)] with x hx hy v
  let u := components q x v
  have hi : L x u = v := (isInvertible_mfderiv_extChartAt hy).inverse_apply_eq.mpr rfl
  have h : B x u u = g.g x v v := by
    change g.g x (L x u) (L x u) = _
    rw [hi]
  rw [← h, ← Real.sqrt_sq (norm_nonneg u), ← Real.sqrt_mul (by positivity)]
  apply Real.sqrt_le_sqrt
  calc
    _ ≤ ‖B x u u‖ := le_abs_self _
    _ ≤ ‖B x‖ * ‖u‖ * ‖u‖ := (B x).le_opNorm₂ u u
    _ ≤ _ := by rw [sq,← mul_assoc]; gcongr

/-- Lift a straight segment in a chart ball and estimate its speed. -/
private lemma short (hM : Closed M) (g : RiemannianMetric M) (q : M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x in 𝓝 q,
      distance g q x ≤ ENNReal.ofReal (C * ‖extChartAt M.model q x - extChartAt M.model q q‖) := by
  obtain ⟨C,hC,h⟩ := metricBound g q
  let c := openChart hM q
  have hq : q ∈ c.source := mem_extChartAt_source q
  have ht := c.map_source hq
  have hi := (c.continuousAt_symm ht).tendsto
  rw [c.left_inv hq] at hi
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (inter_mem (c.open_target.mem_nhds ht)
    (hi.eventually h))
  refine ⟨C,hC,?_⟩
  filter_upwards [c.open_source.mem_nhds hq,
    (c.continuousAt hq).preimage_mem_nhds (Metric.ball_mem_nhds _ hr)] with x hx hx'
  let η := ContinuousAffineMap.lineMap (R := ℝ) (c q) (c x)
  let γ := c.symm ∘ η
  have he : MapsTo η Geometry.unitInterval (Metric.ball (c q) r) := by
    apply Set.mapsTo_iff_image_subset.mpr
    simp only [η,Geometry.unitInterval,ContinuousAffineMap.coe_lineMap_eq,← segment_eq_image_lineMap]
    exact (convex_ball _ _).segment_subset (Metric.mem_ball_self hr) hx'
  have hη : ContMDiffOn 𝓘(ℝ,ℝ) 𝓘(ℝ,Model M) 1 η Geometry.unitInterval :=
    (ContinuousAffineMap.contDiff η).contMDiff.contMDiffOn
  have hg : ContMDiffOn 𝓘(ℝ,ℝ) M.model 1 γ Geometry.unitInterval :=
    (contMDiffOn_extChartAt_symm q).comp hη (fun t ht => (hs (he ht)).1)
  have h0 : γ 0 = q := by simp [γ,η,ContinuousAffineMap.coe_lineMap_eq,c.left_inv hq]
  have h1 : γ 1 = x := by simp [γ,η,ContinuousAffineMap.coe_lineMap_eq,c.left_inv hx]
  unfold distance
  apply iInf_le_of_le γ
  apply iInf_le_of_le hg
  apply iInf_le_of_le h0
  apply iInf_le_of_le h1
  let D := ENNReal.ofReal (C * ‖c x - c q‖)
  have hd : (∫⁻ _t in Geometry.unitInterval, D) = D := by simp [Geometry.unitInterval]
  change length g γ Geometry.unitInterval ≤ D
  rw [← hd]
  apply setLIntegral_mono' measurableSet_Icc
  intro t ht'
  have hu := uniqueDiffOn_Icc zero_lt_one t ht'
  have hv : γ t ∈ (extChartAt M.model q).source := c.map_target (hs (he ht')).1
  have hdif := mfderiv_comp_mfderivWithin t (mdifferentiableAt_extChartAt (I := M.model) (x := q) (by simpa using hv))
    (hg.mdifferentiableOn one_ne_zero t ht') (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr hu)
  have heq : EqOn (extChartAt M.model q ∘ γ) η Geometry.unitInterval :=
    fun s hs' => c.right_inv (hs (he hs')).1
  have hc : components q (γ t) (velocity γ Geometry.unitInterval t) = c x - c q := by
    unfold components velocity
    rw [← ContinuousLinearMap.comp_apply,← hdif, mfderivWithin_congr heq (heq ht'),
      mfderivWithin_eq_fderivWithin]
    change fderivWithin ℝ η (Icc 0 1) t 1 = _
    rw [fderivWithin_eq_fderiv hu (ContinuousAffineMap.differentiableAt η)]
    simp [η]
  apply ENNReal.ofReal_le_ofReal
  exact ((hs (he ht')).2 (velocity γ Geometry.unitInterval t)).trans (by change C * ‖components q (γ t) _‖ ≤ _; rw [hc])

/-- Finite distance from the pole is clopen. Compactness then gives a uniform bound. -/
private lemma bounded (hM : Closed M) [ConnectedSpace M] (g : RiemannianMetric M) (q : M) :
    ∃ D : ℝ≥0∞, D < ⊤ ∧ ∀ x, distance g q x ≤ D := by
  let _ : CompactSpace M := hM.1
  have self (x : M) : distance g x x = 0 := by
    obtain ⟨C,_,h⟩ := short hM g x
    simpa using h.self_of_nhds
  have rev (x y : M) : distance g y x ≤ distance g x y := by
    simpa [self] using triangle g y y x
  have small (x : M) : ∃ D : ℝ≥0∞, D < ⊤ ∧ ∀ᶠ y in 𝓝 x, distance g x y ≤ D := by
    obtain ⟨C,hC,h⟩ := short hM g x
    refine ⟨ENNReal.ofReal C, ENNReal.ofReal_lt_top, ?_⟩
    have hc : ContinuousAt (extChartAt M.model x) x :=
      (openChart hM x).continuousAt (mem_extChartAt_source x)
    filter_upwards [h,hc.preimage_mem_nhds (Metric.ball_mem_nhds _ zero_lt_one)] with y hy hy'
    apply hy.trans
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_of_le_one_right hC
    rw [← dist_eq_norm]
    exact le_of_lt hy'
  let S := {x | distance g q x < ⊤}
  have hs : IsClopen S := by
    constructor
    · apply isOpen_compl_iff.mp
      apply isOpen_iff_mem_nhds.mpr
      intro x hx
      obtain ⟨D,hd,h⟩ := small x
      filter_upwards [h] with y hy hy'
      exact hx ((triangle g q y x).trans_lt (ENNReal.add_lt_top.mpr ⟨hy',hy.trans_lt hd⟩))
    · apply isOpen_iff_mem_nhds.mpr
      intro x hx
      obtain ⟨D,hd,h⟩ := small x
      filter_upwards [h] with y hy
      exact (triangle g q x y).trans_lt (ENNReal.add_lt_top.mpr ⟨hx,
        (rev x y).trans_lt (hy.trans_lt hd)⟩)
  have hall := hs.eq_univ ⟨q,by simp [S,self]⟩
  suffices ∃ D : ℝ≥0∞, D < ⊤ ∧ ∀ x ∈ (univ : Set M), distance g q x ≤ D by simpa using this
  apply isCompact_univ.induction_on (p := fun s => ∃ D : ℝ≥0∞, D < ⊤ ∧ ∀ x ∈ s, distance g q x ≤ D)
  · exact ⟨0,by simp⟩
  · rintro s t hst ⟨D,hd,h⟩
    exact ⟨D,hd,fun x hx => h x (hst hx)⟩
  · rintro s t ⟨A,ha,h⟩ ⟨B,hb,k⟩
    exact ⟨max A B,max_lt ha hb,fun x hx => hx.elim
      (fun hx => le_max_of_le_left (h x hx)) (fun hx => le_max_of_le_right (k x hx))⟩
  · intro x hx
    obtain ⟨D,hd,h⟩ := small x
    refine ⟨_,mem_nhdsWithin_of_mem_nhds h,distance g q x + D,
      ENNReal.add_lt_top.mpr ⟨show x ∈ S by rw [hall]; trivial,hd⟩,fun y hy => ?_⟩
    exact (triangle g q x y).trans (add_le_add le_rfl ((rev x y).trans hy))

/-- Interpolate between a coordinate square sum and a global constant. -/
theorem barrier : barrierType := by
  intro M hM hconn g q
  obtain ⟨D,hD,hbd⟩ := bounded hM g q
  obtain ⟨C,hC,h⟩ := short hM g q
  obtain ⟨b,_,hb⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := M.model) q).mem_iff.mp h
  let z (x : M) := extChartAt M.model q x - extChartAt M.model q q
  let F (x : M) := C ^ 2 * (∑ i : Fin M.dim, (z x i) ^ 2)
  let A := D.toReal ^ 2
  let f (x : M) := b x * F x + (1 - b x) * A
  have hp (x) : 0 ≤ F x := by unfold F; positivity
  have ha : 0 ≤ A := sq_nonneg _
  have hn (x) : 0 ≤ f x := add_nonneg (mul_nonneg b.nonneg (hp x))
    (mul_nonneg (sub_nonneg.mpr b.le_one) ha)
  refine ⟨f,?_,by simp [f,F,z],hn,?_⟩
  · have hz : ContMDiffOn M.model 𝓘(ℝ,Model M) ∞ z (chartAt (SmoothManifolds.ModelData.ModelSpace M.dim M.kind) q).source :=
      contMDiffOn_extChartAt.sub contMDiffOn_const
    have hf : ScalarOn M (chartAt (SmoothManifolds.ModelData.ModelSpace M.dim M.kind) q).source F := by
      apply contMDiffOn_const.mul
      apply contMDiffOn_finsetSum
      intro i _
      have hi : ContMDiffOn M.model 𝓘(ℝ,ℝ) ∞ (fun x => z x i) (chartAt (SmoothManifolds.ModelData.ModelSpace M.dim M.kind) q).source :=
        (ContinuousLinearMap.proj i : Model M →L[ℝ] ℝ).contDiff.contMDiff.comp_contMDiffOn hz
      simp only [sq]
      exact hi.mul hi
    exact ((b.contMDiff_smul hf).add ((contMDiff_const.sub b.contMDiff).mul contMDiff_const)).contMDiffOn
  intro x
  have hd : distance g q x ^ 2 ≤ ENNReal.ofReal A := by
    unfold A
    rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hD.ne]
    exact pow_le_pow_left₀ (by positivity) (hbd x) _
  by_cases hx : b x = 0
  · simpa [f,hx] using hd
  have hl : distance g q x ^ 2 ≤ ENNReal.ofReal (F x) := by
    have hle : distance g q x ≤ ENNReal.ofReal (C * ‖z x‖) := hb (subset_tsupport _ hx)
    apply (pow_le_pow_left₀ (by positivity) hle 2).trans
    rw [← ENNReal.ofReal_pow (by positivity),mul_pow]
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    rw [← Real.le_sqrt (norm_nonneg _) (by positivity)]
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro i
    rw [Real.le_sqrt (norm_nonneg _) (by positivity),Real.norm_eq_abs,sq_abs]
    exact Finset.single_le_sum (f := fun i => (z x i) ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ i)
  rcases le_total (F x) A with hh|hh
  · exact hl.trans (ENNReal.ofReal_le_ofReal (by
      unfold f
      nlinarith [mul_nonneg (sub_nonneg.mpr (b.le_one (x := x))) (sub_nonneg.mpr hh)]))
  · exact hd.trans (ENNReal.ofReal_le_ofReal (by
      unfold f
      nlinarith [mul_nonneg (b.nonneg (x := x)) (sub_nonneg.mpr hh)]))

end IndexGeometry.GEO12.KernelData
