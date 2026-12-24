import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MotionAtInfinity
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.WeakCoordinates
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.HomeomorphismDerivative
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch07.SphereTopology
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Batteries.Tactic.OpenPrivate

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ContDiff ENNReal Topology

namespace YeChenExp
open Specs.YeChenExp.MotionAtInfinity

open private locallyL2_locallyIntegrable continuousOn_memLp_top fderiv_apply_zero_off
  holomorphic_smooth_complex wirtinger_source wirtingerBar_source
  wirtinger_mul_left wirtingerBar_mul_left from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.WeakCoordinates

private theorem gradient_mono {V U : Set ℂ} {f X Y : ℂ → ℂ}
    (h : HasWeakGradientOn U f X Y) (hV : IsOpen V) (hVU : V ⊆ U) :
    HasWeakGradientOn V f X Y := by
  have restrictPartial {e : ℂ} {g : ℂ → ℂ} (hg : HasWeakPartialOn U e f g)
      (hg2 : LocallyL2On U g) :
      HasWeakPartialOn V e f g := by
    refine ⟨hV, locallyL2_locallyIntegrable hV (fun K hK hs => h.1 K hK (hs.trans hVU)),
      locallyL2_locallyIntegrable hV (fun K hK hs => hg2 K hK (hs.trans hVU)), ?_⟩
    intro φ hφ
    have ht := hg.2.2.2 φ ⟨hφ.1, hφ.2.1, hφ.2.2.trans hVU⟩
    have hl (W : Set ℂ) (hW : tsupport φ ⊆ W) :
        (∫ z in W, g z * φ z ∂planeArea) = ∫ z, g z * φ z ∂planeArea :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
        rw [Function.notMem_support.mp (fun hs => hz (hW (subset_tsupport φ hs))), mul_zero]
    have hr (W : Set ℂ) (hW : tsupport φ ⊆ W) :
        (∫ z in W, f z * fderiv ℝ φ z e ∂planeArea) = ∫ z, f z * fderiv ℝ φ z e ∂planeArea :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
        rw [fderiv_apply_zero_off (fun hc => hz (hW hc)) e, mul_zero]
    rwa [hl U (hφ.2.2.trans hVU), hr U (hφ.2.2.trans hVU),
      ← hl V hφ.2.2, ← hr V hφ.2.2] at ht
  exact ⟨fun K hK hKV => h.1 K hK (hKV.trans hVU),
    fun K hK hKV => h.2.1 K hK (hKV.trans hVU),
    fun K hK hKV => h.2.2.1 K hK (hKV.trans hVU),
    restrictPartial h.2.2.2.1 h.2.1, restrictPartial h.2.2.2.2 h.2.2.1⟩

private def punctured : Set ℂ := {0}ᶜ

private theorem punctured_open : IsOpen punctured := isClosed_singleton.isOpen_compl

private theorem inv_holomorphic : D12Complex.HolomorphicOn punctured (fun z : ℂ => z⁻¹) :=
  ⟨punctured_open, fun _ hz => (hasDerivAt_inv hz).differentiableAt⟩

private def inversion : OpenPartialHomeomorph ℂ ℂ where
  toPartialEquiv :=
    { toFun := fun z => z⁻¹
      invFun := fun z => z⁻¹
      source := punctured
      target := punctured
      map_source' := fun _ hz => inv_ne_zero hz
      map_target' := fun _ hz => inv_ne_zero hz
      left_inv' := fun _ _ => inv_inv _
      right_inv' := fun _ _ => inv_inv _ }
  open_source := punctured_open
  open_target := punctured_open
  continuousOn_toFun := continuousOn_inv₀
  continuousOn_invFun := continuousOn_inv₀

private theorem inv_fderiv {z : ℂ} (hz : z ≠ 0) (v : ℂ) :
    fderiv ℝ (fun w : ℂ => w⁻¹) z v = reciprocalDerivative z * v := by
  have hd : HasFDerivAt (fun w : ℂ => w⁻¹) _ z :=
    (hasDerivAt_inv hz).restrictScalars (𝕜 := ℝ)
  rw [hd.fderiv]
  simp [reciprocalDerivative, Specs.YeChenExp.WeakData.reciprocalDerivative, mul_comm]

/-- In the reciprocal chart, the one-point extension is an open embedding
on a disk about zero with bounded image. -/
private theorem chart_near_infty (h : ℂ ≃ₜ ℂ) :
    ∃ r > (0 : ℝ),
      let D := Metric.ball (0 : ℂ) r
      let F := chartMap h.onePointCongr .reciprocal .reciprocal
      D ⊆ chartMapDomain h.onePointCongr .reciprocal .reciprocal ∧
      IsOpenEmbedding (fun z : D => F z) ∧
      MapsTo F D (Metric.ball 0 1) := by
  obtain ⟨heS, heT, e, he⟩ := D12Complex.infinityChart_homeomorph
  let c : OpenPartialHomeomorph Sphere ℂ :=
    { toPartialEquiv := D12Complex.infinityChart
      open_source := heS
      open_target := heT
      continuousOn_toFun := by rw [← he]; exact e.continuousOn
      continuousOn_invFun := by rw [← he]; exact e.continuousOn_symm }
  let H := h.onePointCongr
  let W := chartMapDomain H .reciprocal .reciprocal
  let F := chartMap H .reciprocal .reciprocal
  let g := c.symm.trans (H.toOpenPartialHomeomorph.trans c)
  have hgW : g.source = W := by
    dsimp only [g]
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.trans_source]
    change c.target ∩ c.symm ⁻¹' (univ ∩ H ⁻¹' c.source) = W
    rw [univ_inter]
    rfl
  have hgF : (g : ℂ → ℂ) = F := rfl
  have h0 : (0 : ℂ) ∈ W := by
    change (0 : ℂ) ∈ D12Complex.infinityChart.target ∧
      H (D12Complex.infinityParametrization 0) ∈ D12Complex.infinityChart.source
    refine ⟨mem_univ _, ?_⟩
    change H (D12Complex.infinityParametrization 0) ≠ D12Complex.sphereFinite 0
    rw [show D12Complex.infinityParametrization 0 = D12Complex.sphereInfty by
      simp [D12Complex.infinityParametrization]]
    exact OnePoint.infty_ne_coe 0
  have hF0 : F 0 = 0 := by
    change D12Complex.infinityCoordinate (H (D12Complex.infinityParametrization 0)) = 0
    rw [show D12Complex.infinityParametrization 0 = D12Complex.sphereInfty by
      simp [D12Complex.infinityParametrization]]
    rfl
  have hW : IsOpen W := hgW ▸ g.open_source
  have hFW : ContinuousOn F W := hgF ▸ hgW ▸ g.continuousOn
  have hN : W ∩ F ⁻¹' Metric.ball 0 1 ∈ 𝓝 (0 : ℂ) :=
    (hFW.isOpen_inter_preimage hW Metric.isOpen_ball).mem_nhds
      ⟨h0, by change F 0 ∈ Metric.ball (0 : ℂ) 1; rw [hF0]; exact Metric.mem_ball_self zero_lt_one⟩
  obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.mp hN
  have hsub : Metric.ball (0 : ℂ) r ⊆ W := fun _ hz => (hrsub hz).1
  refine ⟨r, hr, hsub, ?_, fun _ hz => (hrsub hz).2⟩
  rw [← hgW] at hsub
  change IsOpenEmbedding (fun z : Metric.ball (0 : ℂ) r => F z)
  rw [← hgF]
  exact g.isOpenEmbedding_restrict.comp (.inclusion hsub (Metric.isOpen_ball.preimage continuous_subtype_val))

open private ae_inv from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.SphereArea
open private realLinear_det from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.HomeomorphismDerivative

private theorem gradient_congr_function {U : Set ℂ} {f g X Y : ℂ → ℂ}
    (hf : HasWeakGradientOn U f X Y) (hU : IsOpen U) (he : EqOn f g U) :
    HasWeakGradientOn U g X Y := by
  have hp {e : ℂ} {T : ℂ → ℂ} (h : HasWeakPartialOn U e f T) :
      HasWeakPartialOn U e g T := by
    refine ⟨hU, h.2.1.congr (ae_restrict_of_forall_mem hU.measurableSet he), h.2.2.1, ?_⟩
    intro φ hφ
    have hi : (∫ z in U, f z * fderiv ℝ φ z e ∂planeArea) =
        ∫ z in U, g z * fderiv ℝ φ z e ∂planeArea :=
      setIntegral_congr_fun hU.measurableSet (fun z hz => by rw [he hz])
    rw [← hi]
    exact h.2.2.2 φ hφ
  refine ⟨fun K hK hKU => (memLp_congr_ae ?_).mp (hf.1 K hK hKU), hf.2.1, hf.2.2.1,
    hp hf.2.2.2.1, hp hf.2.2.2.2⟩
  exact ae_restrict_of_forall_mem hK.measurableSet (he.mono hKU)

private theorem punctured_gradient (h : ℂ ≃ₜ ℂ) {D : Set ℂ} (hD : IsOpen D)
    (hsub : D ⊆ chartMapDomain h.onePointCongr .reciprocal .reciprocal)
    (k : ℝ) (dx dy : ℂ → ℂ) (hw : HasWeakGradientOn univ h dx dy)
    (hk : ∀ᵐ z ∂planeArea, ‖wirtingerBar (dx z) (dy z)‖ ≤ k * ‖wirtinger (dx z) (dy z)‖) :
    let F := chartMap h.onePointCongr .reciprocal .reciprocal
    ∃ X Y : ℂ → ℂ, HasWeakGradientOn (D ∩ punctured) F X Y ∧
      ∀ᵐ z ∂planeArea.restrict (D ∩ punctured),
        ‖wirtingerBar (X z) (Y z)‖ ≤ k * ‖wirtinger (X z) (Y z)‖ := by
  dsimp only
  let U := D ∩ punctured
  have hU : IsOpen U := hD.inter punctured_open
  let u : ℂ → ℂ := fun z => h z⁻¹
  let inv : ℂ → ℂ := fun z => z⁻¹
  let P z := WeakCoordinates.columns (dx z⁻¹) (dy z⁻¹) (fderiv ℝ inv z 1)
  let Q z := WeakCoordinates.columns (dx z⁻¹) (dy z⁻¹) (fderiv ℝ inv z Complex.I)
  have hs := WeakCoordinates.weak_source_chain inversion
    ((holomorphic_smooth_complex inv_holomorphic).restrict_scalars ℝ)
    ((holomorphic_smooth_complex inv_holomorphic).restrict_scalars ℝ)
    h.continuous.continuousOn (gradient_mono hw punctured_open (subset_univ _))
  have hu : MapsTo u U punctured := by
    intro z hz
    have hz0 : z ≠ 0 := hz.2
    have ht := (hsub hz.1).2
    change h.onePointCongr (D12Complex.infinityParametrization z) ≠
      D12Complex.sphereFinite 0 at ht
    rw [show D12Complex.infinityParametrization z = D12Complex.sphereFinite z⁻¹ by
      simp [D12Complex.infinityParametrization, hz0]] at ht
    exact fun he => ht (congrArg D12Complex.sphereFinite he)
  have hc : ContinuousOn u U :=
    h.continuous.comp_continuousOn (continuousOn_inv₀.mono inter_subset_right)
  have ht := WeakCoordinates.weak_target_chain punctured_open
    ((holomorphic_smooth_complex inv_holomorphic).restrict_scalars ℝ) hu hc
    (gradient_mono (show HasWeakGradientOn punctured u P Q from hs) hU inter_subset_right)
  let X z := fderiv ℝ inv (u z) (P z)
  let Y z := fderiv ℝ inv (u z) (Q z)
  refine ⟨X, Y, gradient_congr_function ht hU ?_, ?_⟩
  · intro z hz
    have hz0 : z ≠ 0 := hz.2
    change (h z⁻¹)⁻¹ = D12Complex.infinityCoordinate
      (h.onePointCongr (D12Complex.infinityParametrization z))
    rw [show D12Complex.infinityParametrization z = D12Complex.sphereFinite z⁻¹ by
      simp [D12Complex.infinityParametrization, hz0]]
    rfl
  · filter_upwards [(ae_inv hk).filter_mono (ae_mono Measure.restrict_le_self),
      ae_restrict_mem (μ := planeArea) hU.measurableSet] with z hz hzU
    have hz0 : z ≠ 0 := hzU.2
    change ‖wirtingerBar (X z) (Y z)‖ ≤ k * ‖wirtinger (X z) (Y z)‖
    have hzu : u z ≠ 0 := hu hzU
    simp only [X, Y, inv, inv_fderiv hzu, wirtinger_mul_left, wirtingerBar_mul_left]
    simp only [P, Q, inv, inv_fderiv hz0, mul_one, wirtinger_source, wirtingerBar_source,
      norm_mul, Complex.norm_conj]
    calc
      _ ≤ ‖reciprocalDerivative (u z)‖ *
          ((k * ‖wirtinger (dx z⁻¹) (dy z⁻¹)‖) * ‖reciprocalDerivative z‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hz (norm_nonneg _)) (norm_nonneg _)
      _ = _ := by ring


private theorem column_energy_le (A : ℂ →L[ℝ] ℂ) {k : ℝ}
    (hk0 : 0 ≤ k) (hk1 : k < 1)
    (hd : ‖wirtingerBar (A 1) (A Complex.I)‖ ≤ k * ‖wirtinger (A 1) (A Complex.I)‖) :
    ‖A 1‖ ^ 2 + ‖A Complex.I‖ ^ 2 ≤ (4 / (1 - k ^ 2)) * |A.det| := by
  let p := ‖wirtinger (A 1) (A Complex.I)‖
  let q := ‖wirtingerBar (A 1) (A Complex.I)‖
  have hp : 0 ≤ p := norm_nonneg _
  have hq : 0 ≤ q := norm_nonneg _
  have hqk : q ≤ k * p := hd
  have hqp : q ≤ p := hqk.trans (mul_le_of_le_one_left hp hk1.le)
  have hsq : q ^ 2 ≤ k ^ 2 * p ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hq hqk 2
  have hsq' : q ^ 2 ≤ p ^ 2 := pow_le_pow_left₀ hq hqp 2
  have hh : 0 < 1 - k ^ 2 := by nlinarith [mul_nonneg hk0 (sub_nonneg.mpr hk1.le)]
  have hj : A.det = p ^ 2 - q ^ 2 := realLinear_det A
  have hc : ‖A 1‖ ^ 2 + ‖A Complex.I‖ ^ 2 = 2 * (p ^ 2 + q ^ 2) := by
    symm
    have hcols := sphericalHilbertSchmidtSq_columns 0 0 (A 1) (A Complex.I)
    let σ := sphericalScale 0
    change (σ / σ) ^ 2 * (2 * (p ^ 2 + q ^ 2)) =
      (σ / σ) ^ 2 * (‖A 1‖ ^ 2 + ‖A Complex.I‖ ^ 2) at hcols
    have hσ : σ ≠ 0 := by
      change 1 / (1 + ‖(0 : ℂ)‖ ^ 2) ≠ 0
      norm_num
    simpa only [div_self hσ, one_pow, one_mul] using hcols
  rw [hc, hj, abs_of_nonneg (sub_nonneg.mpr hsq'), div_mul_eq_mul_div,
    le_div_iff₀ hh]
  calc
    2 * (p ^ 2 + q ^ 2) * (1 - k ^ 2) ≤ 4 * p ^ 2 * (1 - k ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith) hh.le
    _ ≤ 4 * (p ^ 2 - q ^ 2) := by nlinarith only [hsq]

/-- Apply change of variables on the full-measure set where the weak
columns give the classical differential. -/
private theorem finite_gradient_energy {U : Set ℂ} {f X Y : ℂ → ℂ}
    (h : HasWeakGradientOn U f X Y)
    (he : IsOpenEmbedding (fun z : U => f z))
    (hb : MapsTo f U (Metric.ball 0 1)) {k : ℝ} (hk : k < 1)
    (hd : ∀ᵐ z ∂planeArea.restrict U, ‖wirtingerBar (X z) (Y z)‖ ≤ k * ‖wirtinger (X z) (Y z)‖) :
    MemLp X 2 (planeArea.restrict U) ∧ MemLp Y 2 (planeArea.restrict U) := by
  let A z := Complex.reCLM.smulRight (X z) + Complex.imCLM.smulRight (Y z)
  let S := {z ∈ U | HasFDerivAt f (A z) z}
  let m := max k 0
  let C := 4 / (1 - m ^ 2)
  have hm : m < 1 := max_lt hk zero_lt_one
  have hm0 : 0 ≤ m := le_max_right _ _
  have hU := h.2.2.2.1.1
  have hdiff := ae_homeomorphism_hasFDerivAt he h
  have hSU : S =ᵐ[planeArea] U := by
    filter_upwards [(ae_restrict_iff' hU.measurableSet).mp hdiff] with z hz
    exact propext ⟨And.left, fun hzU => ⟨hzU, hz hzU⟩⟩
  have hJac : (∫⁻ z in U, ENNReal.ofReal |(A z).det| ∂planeArea) < ⊤ := by
    rw [← Measure.restrict_congr_set hSU]
    rw [lintegral_abs_det_fderiv_eq_addHaar_image₀ planeArea
      (hU.measurableSet.nullMeasurableSet.congr hSU.symm)
      (fun z hz => hz.2.hasFDerivWithinAt)]
    · exact (measure_mono (image_subset_iff.mpr (hb.mono_left fun _ hz => hz.1))).trans_lt
        (Metric.isBounded_ball.measure_lt_top)
    · intro x hx y hy hxy
      have hxy' : (⟨x, hx.1⟩ : U) = ⟨y, hy.1⟩ := he.injective hxy
      exact congrArg Subtype.val hxy'
  have hbound : ∀ᵐ z ∂planeArea.restrict U,
      ‖X z‖ ^ 2 + ‖Y z‖ ^ 2 ≤ C * |(A z).det| := by
    filter_upwards [hd] with z hz
    have hx : A z 1 = X z := by simp [A]
    have hy : A z Complex.I = Y z := by simp [A]
    have hzm := hz.trans (mul_le_mul_of_nonneg_right (le_max_left k 0) (norm_nonneg _))
    have hgrad := column_energy_le (A z) hm0 hm (by rwa [hx, hy])
    rwa [hx, hy] at hgrad
  have hfinite {g : ℂ → ℂ} (hg : AEStronglyMeasurable g (planeArea.restrict U))
      (hgle : ∀ᵐ z ∂planeArea.restrict U, ‖g z‖ ^ 2 ≤ C * |(A z).det|) :
      MemLp g 2 (planeArea.restrict U) := by
    apply (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top
      (p := 2) (by norm_num) (by simp) hg).2
    have hle : (∫⁻ z in U, ‖g z‖ₑ ^ (2 : ℝ) ∂planeArea) ≤
        ENNReal.ofReal C * (∫⁻ z in U, ENNReal.ofReal |(A z).det| ∂planeArea) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_mono_ae
      filter_upwards [hgle] with z hz
      rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
        ← ENNReal.ofReal_mul' (abs_nonneg _)]
      exact ENNReal.ofReal_le_ofReal hz
    simpa using hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hJac)
  exact ⟨hfinite (h.2.2.2.1.2.2.1.aestronglyMeasurable)
      (hbound.mono fun z hz => (le_add_of_nonneg_right (sq_nonneg ‖Y z‖)).trans hz),
    hfinite (h.2.2.2.2.2.2.1.aestronglyMeasurable)
      (hbound.mono fun z hz => (le_add_of_nonneg_left (sq_nonneg ‖X z‖)).trans hz)⟩

private theorem ae_punctured : ∀ᵐ z ∂planeArea, z ∈ punctured := by
  rw [ae_iff]
  change planeArea {z : ℂ | ¬ z ∈ ({0}ᶜ : Set ℂ)} = 0
  simp

private theorem restrict_punctured (D : Set ℂ) :
    planeArea.restrict (D ∩ punctured) = planeArea.restrict D := by
  apply Measure.restrict_congr_set
  filter_upwards [ae_punctured] with z hz
  exact propext (and_iff_left hz)

private def unitBump : ContDiffBump (0 : ℂ) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

private def scale (n : ℕ) : ℂ →L[ℝ] ℂ :=
  (n : ℝ) • ContinuousLinearMap.id ℝ ℂ

private def cutoff (n : ℕ) (z : ℂ) : ℂ :=
  1 - (unitBump (scale n z) : ℂ)

private theorem cutoff_smooth (n : ℕ) : ContDiff ℝ ∞ (cutoff n) := by
  exact contDiff_const.sub (Complex.ofRealCLM.contDiff.comp
    (unitBump.contDiff.comp (scale n).contDiff))

private theorem cutoff_norm (n : ℕ) (z : ℂ) : ‖cutoff n z‖ ≤ 1 := by
  rw [cutoff, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr unitBump.le_one)]
  linarith [unitBump.nonneg' (scale n z)]

private theorem cutoff_zero_near_origin (n : ℕ) : cutoff n =ᶠ[𝓝 (0 : ℂ)] 0 := by
  have h : ∀ᶠ z in 𝓝 (0 : ℂ), scale n z ∈ Metric.ball (0 : ℂ) (1 / 2) :=
    (scale n).continuous.continuousAt (Metric.isOpen_ball.mem_nhds (by
      rw [map_zero]; exact Metric.mem_ball_self (by norm_num)))
  filter_upwards [h] with z hz
  rw [cutoff, unitBump.one_of_mem_closedBall (Metric.ball_subset_closedBall hz)]
  norm_num

private theorem cutoff_eventual {z : ℂ} (hz : z ≠ 0) (e : ℂ) :
    ∀ᶠ n : ℕ in atTop, cutoff n z = 1 ∧ fderiv ℝ (cutoff n) z e = 0 := by
  have hlarge : ∀ᶠ n : ℕ in atTop, (‖z‖)⁻¹ < (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
  filter_upwards [hlarge] with n hn
  have hg : 1 < ‖scale n z‖ := by
    simpa [scale, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)] using
      (inv_lt_iff_one_lt_mul₀ (norm_pos_iff.mpr hz)).mp hn
  have hlocal : cutoff n =ᶠ[𝓝 z] 1 := by
    have hopen : IsOpen {w : ℂ | 1 < ‖scale n w‖} :=
      isOpen_lt continuous_const (scale n).continuous.norm
    filter_upwards [hopen.mem_nhds hg] with w hw
    have hb : unitBump (scale n w) = 0 := by
      apply Function.notMem_support.mp
      rw [unitBump.support_eq, Metric.mem_ball, dist_zero_right]
      exact not_lt_of_ge hw.le
    simp [cutoff, hb]
  exact ⟨hlocal.eq_of_nhds, by rw [hlocal.fderiv_eq]; simp⟩

private theorem cutoff_derivative_bound (e : ℂ) :
    ∃ C ≥ (0 : ℝ), ∀ n : ℕ, ∀ z : ℂ, ‖fderiv ℝ (cutoff n) z e‖ ≤ C * ‖z‖⁻¹ := by
  let b : ℂ → ℂ := fun z => (unitBump z : ℂ)
  have hs : ContDiff ℝ ∞ b := Complex.ofRealCLM.contDiff.comp unitBump.contDiff
  have htb : tsupport b ⊆ Metric.closedBall 0 1 := by
    change tsupport b ⊆ Metric.closedBall 0 unitBump.rOut
    rw [← unitBump.tsupport_eq]
    exact closure_mono (fun z hz => by
      exact fun hw => hz (show b z = 0 by simp [b, hw]))
  have hbcont : Continuous (fun z => fderiv ℝ b z e) :=
    (hs.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    hbcont.continuousOn
  let C := max M 0
  have hC : 0 ≤ C := le_max_right _ _
  refine ⟨C, hC, fun n z => ?_⟩
  have hd : HasFDerivAt (cutoff n)
      (-((fderiv ℝ b (scale n z)).comp (scale n))) z := by
    exact (hasFDerivAt_const (1 : ℂ) z).sub
      ((hs.differentiable (by simp) _).hasFDerivAt.comp z (scale n).hasFDerivAt) |>.congr_fderiv
        (by simp)
  rw [hd.fderiv]
  change ‖-((fderiv ℝ b (scale n z)) ((n : ℝ) • e))‖ ≤ _
  rw [norm_neg, map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  by_cases hz : scale n z ∈ Metric.closedBall (0 : ℂ) 1
  · by_cases hn : z = 0
    · subst z
      have hzero : fderiv ℝ b (0 : ℂ) e = 0 := by
        have he : b =ᶠ[𝓝 (0 : ℂ)] 1 := by
          filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self
            (show (0 : ℝ) < 1 / 2 by norm_num) : (0 : ℂ) ∈ Metric.ball 0 (1 / 2))] with w hw
          simp [b, unitBump.one_of_mem_closedBall (Metric.ball_subset_closedBall hw)]
        rw [he.fderiv_eq]
        simp
      simp [hzero]
    · have hscale : (n : ℝ) ≤ ‖z‖⁻¹ := by
        rw [← one_div, le_div_iff₀ (norm_pos_iff.mpr hn)]
        simpa [Metric.mem_closedBall, dist_zero_right, scale, norm_smul,
          Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)] using hz
      exact (mul_le_mul hscale ((hM _ hz).trans (le_max_left _ _)) (norm_nonneg _)
        (inv_nonneg.mpr (norm_nonneg _))).trans_eq (mul_comm _ _)
  · simp [fderiv_apply_zero_off (fun h => hz (htb h)) e,
      mul_nonneg hC (inv_nonneg.mpr (norm_nonneg _))]

private theorem integrableOn_inv_norm {K : Set ℂ} (hK : IsCompact K) :
    IntegrableOn (fun z : ℂ => ‖z‖⁻¹) K planeArea := by
  apply LocallyIntegrable.integrableOn_isCompact _ hK
  refine locallyIntegrable_of_norm_le_rpow (C := 1) (α := 1)
    (by norm_num [Complex.finrank_real_complex]) (by norm_num [Complex.finrank_real_complex]) ?_ ?_
  · exact Eventually.of_forall fun z => by
      rw [Real.rpow_neg (norm_nonneg z), Real.rpow_one, one_mul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (norm_nonneg z))]
  · exact (continuous_norm.measurable.inv).aestronglyMeasurable

private theorem locallyL2_of_continuousOn {D : Set ℂ} {f : ℂ → ℂ}
    (hf : ContinuousOn f D) : LocallyL2On D f := by
  intro K hK hKD
  let : IsFiniteMeasure (planeArea.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  exact (continuousOn_memLp_top hK (hf.mono hKD)).mono_exponent le_top

/-- Remove the point in the weak integration-by-parts formula. The derivative
of the cutoff is dominated by a constant times the locally integrable
function `1 / ‖z‖`. -/
private theorem partial_through_zero {D : Set ℂ} {f v : ℂ → ℂ} {e : ℂ}
    (hD : IsOpen D) (hf : ContinuousOn f D) (hv : MemLp v 2 (planeArea.restrict D))
    (hw : HasWeakPartialOn (D ∩ punctured) e f v) : HasWeakPartialOn D e f v := by
  have hl := locallyL2_of_continuousOn hf
  have hvL : LocallyL2On D v := fun K _ hKD => hv.mono_measure (Measure.restrict_mono hKD le_rfl)
  refine ⟨hD, locallyL2_locallyIntegrable hD hl, locallyL2_locallyIntegrable hD hvL, ?_⟩
  intro φ hφ
  let K := tsupport φ
  have hK : IsCompact K := hφ.2.1
  have hKD : K ⊆ D := hφ.2.2
  let ψ (n : ℕ) (z : ℂ) := cutoff n z * φ z
  have hψs (n : ℕ) : ContDiff ℝ ∞ (ψ n) := (cutoff_smooth n).mul hφ.1
  have hψK (n : ℕ) : tsupport (ψ n) ⊆ K := tsupport_mul_subset_right
  have hψ (n : ℕ) : IsWeakTest (D ∩ punctured) (ψ n) := by
    refine ⟨hψs n, hK.of_isClosed_subset (isClosed_tsupport _) (hψK n), fun z hz => ⟨
      hKD (hψK n hz), ?_⟩⟩
    have h0 : (0 : ℂ) ∉ tsupport (ψ n) := by
      apply notMem_tsupport_iff_eventuallyEq.mpr
      filter_upwards [cutoff_zero_near_origin n] with w hw
      simp [ψ, show cutoff n w = 0 from hw]
    exact fun hz0 => h0 (hz0 ▸ hz)
  have hpair (n : ℕ) :
      (∫ z in K, v z * ψ n z ∂planeArea) =
        -(∫ z in K, f z * fderiv ℝ (ψ n) z e ∂planeArea) := by
    have hwψ := hw.2.2.2 _ (hψ n)
    rw [restrict_punctured] at hwψ
    have hl (S : Set ℂ) (hS : K ⊆ S) :
        (∫ z in S, v z * ψ n z ∂planeArea) = ∫ z, v z * ψ n z ∂planeArea :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
        rw [Function.notMem_support.mp (fun hs => hz (hS (hψK n (subset_tsupport _ hs)))), mul_zero]
    have hr (S : Set ℂ) (hS : K ⊆ S) :
        (∫ z in S, f z * fderiv ℝ (ψ n) z e ∂planeArea) =
          ∫ z, f z * fderiv ℝ (ψ n) z e ∂planeArea :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
        rw [fderiv_apply_zero_off (fun hs => hz (hS (hψK n hs))) e, mul_zero]
    rwa [hl D hKD, hr D hKD, ← hl K Subset.rfl, ← hr K Subset.rfl] at hwψ
  have hfK : ContinuousOn f K := hf.mono hKD
  have hφe : Continuous (fun z => fderiv ℝ φ z e) :=
    (hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hderiv (n : ℕ) (z : ℂ) :
      fderiv ℝ (ψ n) z e = fderiv ℝ (cutoff n) z e * φ z + cutoff n z * fderiv ℝ φ z e := by
    have h := ((cutoff_smooth n).differentiable (by simp) z).hasFDerivAt.mul
      (hφ.1.differentiable (by simp) z).hasFDerivAt
    change fderiv ℝ (cutoff n * φ) z e = _
    rw [h.fderiv]
    simp [add_comm, mul_comm]
  have hlimitLeft : Tendsto (fun n => ∫ z in K, v z * ψ n z ∂planeArea) atTop
      (𝓝 (∫ z in K, v z * φ z ∂planeArea)) := by
    let : IsFiniteMeasure (planeArea.restrict K) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
    have hvi : IntegrableOn v K planeArea := (hvL K hK hKD).integrable (by norm_num)
    have hInt := (hvi.mul_continuousOn hφ.1.continuous.continuousOn hK).norm
    apply tendsto_integral_of_dominated_convergence (fun z => ‖v z * φ z‖)
    · intro n
      exact hvi.aestronglyMeasurable.mul (hψs n).continuous.aestronglyMeasurable
    · exact hInt
    · intro n
      exact Eventually.of_forall fun z => by
        dsimp [ψ]
        rw [← mul_assoc, mul_comm (v z) (cutoff n z), mul_assoc, norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (cutoff_norm _ _)
    · filter_upwards [ae_restrict_of_ae ae_punctured] with z hz
      apply tendsto_const_nhds.congr'
      filter_upwards [cutoff_eventual hz e] with n hn
      simp [ψ, hn.1]
  obtain ⟨C, hC, hCe⟩ := cutoff_derivative_bound e
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    (hfK.mul hφ.1.continuous.continuousOn)
  let B := C * max M 0
  have hlimitRight : Tendsto (fun n => ∫ z in K, f z * fderiv ℝ (ψ n) z e ∂planeArea) atTop
      (𝓝 (∫ z in K, f z * fderiv ℝ φ z e ∂planeArea)) := by
    apply tendsto_integral_of_dominated_convergence
      (fun z => B * ‖z‖⁻¹ + ‖f z * fderiv ℝ φ z e‖)
    · intro n
      exact (hfK.aestronglyMeasurable hK.measurableSet).mul
        (((hψs n).continuous_fderiv (by simp)).clm_apply continuous_const).aestronglyMeasurable
    · exact ((integrableOn_inv_norm hK).const_mul B).add
        ((hfK.mul hφe.continuousOn).integrableOn_compact hK).norm
    · intro n
      apply ae_restrict_of_forall_mem hK.measurableSet
      intro z hz
      rw [hderiv, mul_add]
      calc
        _ ≤ ‖f z * (fderiv ℝ (cutoff n) z e * φ z)‖ +
              ‖f z * (cutoff n z * fderiv ℝ φ z e)‖ := norm_add_le _ _
        _ ≤ _ := by
          rw [mul_left_comm (f z), ← mul_assoc (f z), mul_comm (f z) (cutoff n z),
            mul_assoc, norm_mul, norm_mul]
          apply add_le_add
          · have hMz : ‖f z‖ * ‖φ z‖ ≤ max M 0 := by
              simpa only [Pi.mul_apply, norm_mul] using (hM z hz).trans (le_max_left M 0)
            calc
              _ ≤ (C * ‖z‖⁻¹) * max M 0 :=
                mul_le_mul (hCe n z) hMz (mul_nonneg (norm_nonneg _) (norm_nonneg _))
                  (mul_nonneg hC (inv_nonneg.mpr (norm_nonneg z)))
              _ = B * ‖z‖⁻¹ := by dsimp [B]; ring
          · rw [norm_mul]
            exact mul_le_of_le_one_left (norm_nonneg _) (cutoff_norm _ _)
    · filter_upwards [ae_restrict_of_ae ae_punctured] with z hz
      apply tendsto_const_nhds.congr'
      filter_upwards [cutoff_eventual hz e] with n hn
      simp [hderiv, hn.1, hn.2]
  have hfinal := tendsto_nhds_unique hlimitLeft
    (hlimitRight.neg.congr' (Eventually.of_forall fun n => (hpair n).symm))
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero, setIntegral_eq_integral_of_forall_compl_eq_zero]
  · rwa [setIntegral_eq_integral_of_forall_compl_eq_zero (s := K),
      setIntegral_eq_integral_of_forall_compl_eq_zero (s := K)] at hfinal
    · intro z hz
      rw [fderiv_apply_zero_off hz e, mul_zero]
    · intro z hz
      rw [Function.notMem_support.mp (fun hs => hz (subset_tsupport _ hs)), mul_zero]
  · intro z hz
    rw [fderiv_apply_zero_off (fun hs => hz (hKD hs)) e, mul_zero]
  · intro z hz
    rw [Function.notMem_support.mp (fun hs => hz (hKD (subset_tsupport _ hs))), mul_zero]

theorem motion_at_infinity : motion_at_infinity_type := by
  intro h k dx dy hk hw hd
  obtain ⟨r, hr, hsub, he, hb⟩ := chart_near_infty h
  let D := Metric.ball (0 : ℂ) r
  let U := D ∩ punctured
  let F := chartMap h.onePointCongr .reciprocal .reciprocal
  have hD : IsOpen D := Metric.isOpen_ball
  have hU : IsOpen U := hD.inter punctured_open
  obtain ⟨X, Y, hgrad, hdist⟩ := punctured_gradient h hD hsub k dx dy hw hd
  have heU : IsOpenEmbedding (fun z : U => F z) :=
    he.comp (.inclusion inter_subset_left (hU.preimage continuous_subtype_val))
  obtain ⟨hX, hY⟩ := finite_gradient_energy hgrad heU (hb.mono_left inter_subset_left) hk hdist
  rw [restrict_punctured] at hX hY hdist
  have hc : ContinuousOn F D := continuousOn_iff_continuous_domRestrict.mpr he.continuous
  refine ⟨r, hr, hsub, X, Y, ?_, hdist⟩
  exact ⟨locallyL2_of_continuousOn hc,
    fun K _ hKD => hX.mono_measure (Measure.restrict_mono hKD le_rfl),
    fun K _ hKD => hY.mono_measure (Measure.restrict_mono hKD le_rfl),
    partial_through_zero hD hc hX hgrad.2.2.2.1,
    partial_through_zero hD hc hY hgrad.2.2.2.2⟩

end YeChenExp
