import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.SmoothParameter
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.SmoothIntegration
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CauchyWeak
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Resolvent
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Topology.UniformSpace.Ascoli
import Batteries.Tactic.OpenPrivate

noncomputable section

open Set MeasureTheory Filter Metric Topology
open scoped ContDiff ENNReal NNReal

namespace YeChenExp.SmoothParameter

open Specs.YeChenExp.Base (planeArea)
open Specs.YeChenExp.Beurling (L2 dz dbar)
open Specs.YeChenExp.CauchyKernel (cauchyPotential cauchyKernel)
open Specs.YeChenExp.Resolvent (Solves coefficientNorm)
open Specs.YeChenExp.SmoothIntegration (SphereSmooth PositiveDegree reciprocal)
open YeChenExp (cauchyPotential_local_l2 cauchyPotential_ae_integrable)

open private measurable_cauchyKernel from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CauchyKernel

private theorem potential_congr {f g : ℂ → ℂ} (he : f =ᵐ[planeArea] g) :
    cauchyPotential f = cauchyPotential g := by
  funext z
  exact integral_congr_ae (he.mono fun w hw => congrArg (· * cauchyKernel (z - w)) hw)

private theorem potential_smul (c : ℂ) (f : ℂ → ℂ) :
    cauchyPotential (c • f) = c • cauchyPotential f := by
  funext z
  change (∫ w, (c * f w) * cauchyKernel (z - w) ∂planeArea) =
    c * ∫ w, f w * cauchyKernel (z - w) ∂planeArea
  simp_rw [mul_assoc, integral_const_mul]

private theorem potential_add_ae {K : Set ℂ} (hK : IsCompact K) {f g : ℂ → ℂ}
    (hf : MemLp f 2 planeArea) (hg : MemLp g 2 planeArea)
    (hf0 : ∀ᵐ w ∂planeArea, w ∉ K → f w = 0)
    (hg0 : ∀ᵐ w ∂planeArea, w ∉ K → g w = 0) :
    cauchyPotential (f + g) =ᵐ[planeArea] cauchyPotential f + cauchyPotential g := by
  filter_upwards [cauchyPotential_ae_integrable f K hK hf hf0,
    cauchyPotential_ae_integrable g K hK hg hg0] with z hzf hzg
  change (∫ w, (f w + g w) * cauchyKernel (z - w) ∂planeArea) =
    (∫ w, f w * cauchyKernel (z - w) ∂planeArea) +
      ∫ w, g w * cauchyKernel (z - w) ∂planeArea
  simp_rw [add_mul]
  exact integral_add hzf hzg

private theorem norm_local_potential (K T : Set ℂ) (hK : IsCompact K) (hT : IsCompact T) :
    ∃ P : L2 →L[ℂ] Lp ℂ 2 (planeArea.restrict T),
      ∀ f : L2, P f =ᵐ[planeArea.restrict T] cauchyPotential (K.indicator f) := by
  let μ := planeArea.restrict T
  obtain ⟨C, hC⟩ := cauchyPotential_local_l2 K T hK hT
  have hm (f : L2) : MemLp (K.indicator f) 2 planeArea :=
    (Lp.memLp f).indicator hK.measurableSet.nullMeasurableSet
  have h0 (f : L2) : ∀ᵐ w ∂planeArea, w ∉ K → K.indicator f w = 0 :=
    Eventually.of_forall fun _ hw => indicator_of_notMem hw _
  have hp (f : L2) : MemLp (cauchyPotential (K.indicator f)) 2 μ :=
    (hC _ _ (hm f) (hm f) (h0 f) (h0 f)).1
  let P : L2 →ₗ[ℂ] Lp ℂ 2 μ :=
    { toFun := fun f => (hp f).toLp _
      map_add' := by
        intro f g
        apply Lp.ext
        refine (MemLp.coeFn_toLp (hp (f + g))).trans ?_
        have hi : (K.indicator (⇑(f + g))) =ᵐ[planeArea]
            K.indicator f + K.indicator g := by
          filter_upwards [Lp.coeFn_add f g] with w hw
          by_cases h : w ∈ K
          · simpa only [indicator_of_mem h, Pi.add_apply] using hw
          · simp [h]
        rw [potential_congr hi]
        exact ((potential_add_ae hK (hm f) (hm g) (h0 f) (h0 g)).filter_mono
          (ae_mono Measure.restrict_le_self)).trans
          (((MemLp.coeFn_toLp (hp f)).symm.add (MemLp.coeFn_toLp (hp g)).symm).trans
            (Lp.coeFn_add _ _).symm)
      map_smul' := by
        intro c f
        apply Lp.ext
        refine (MemLp.coeFn_toLp (hp (c • f))).trans ?_
        have hi : K.indicator (⇑(c • f : L2)) =ᵐ[planeArea] c • K.indicator f := by
          filter_upwards [Lp.coeFn_smul c f] with w hw
          by_cases h : w ∈ K <;> simp [h, hw]
        rw [potential_congr hi, potential_smul]
        exact ((MemLp.coeFn_toLp (hp f)).symm.const_smul c).trans (Lp.coeFn_smul _ _).symm }
  have hbound (f : L2) : ‖P f‖ ≤ (C : ℝ) * ‖f‖ := by
    have hz : Specs.YeChenExp.CauchyKernel.cauchyPotential (0 : ℂ → ℂ) = 0 := by
      funext z
      simp [Specs.YeChenExp.CauchyKernel.cauchyPotential]
    have h := (hC (K.indicator f) 0 (hm f) (MemLp.zero) (h0 f) (by simp)).2
    rw [hz, sub_zero, sub_zero] at h
    have hh : eLpNorm (cauchyPotential (K.indicator f)) 2 μ ≤
        (C : ℝ≥0∞) * eLpNorm (⇑f) 2 planeArea := h.trans (by
      gcongr
      exact eLpNorm_indicator_le (⇑f) hK.measurableSet.nullMeasurableSet)
    change ‖(hp f).toLp _‖ ≤ _
    rw [Lp.norm_toLp, Lp.norm_def]
    exact (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top
      (Lp.memLp f).eLpNorm_ne_top) hh).trans_eq (by rw [ENNReal.toReal_mul]; simp)
  exact ⟨P.mkContinuous C hbound, fun f => MemLp.coeFn_toLp (hp f)⟩

private def diskAverage (z : ℂ) (r : ℝ) (f : ℂ → ℂ) : ℂ :=
  ⨍ w in closedBall z r, f w ∂planeArea

private theorem differentiable_diskAverage (K : Set ℂ) (hK : IsCompact K)
    {D : Set ℂ} {u : ℂ → L2} {h : ℂ → ℂ → ℂ} (hu : DifferentiableOn ℂ u D)
    (he : ∀ t ∈ D, h t = fun w => w + cauchyPotential (K.indicator (u t)) w)
    (z : ℂ) (r : ℝ) :
    DifferentiableOn ℂ (fun t => diskAverage z r (h t)) D := by
  let T := closedBall z r
  let μ := planeArea.restrict T
  have : IsFiniteMeasure μ := ⟨by
    simp only [μ, Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact (isCompact_closedBall _ _).measure_lt_top⟩
  obtain ⟨P, hP⟩ := norm_local_potential K T hK (isCompact_closedBall z r)
  let I : Lp ℂ 2 μ →L[ℂ] ℂ :=
    (ContinuousLinearMap.mul ℂ ℂ).lpPairing μ 2 2 ((memLp_const (1 : ℂ)).toLp _)
  have hI (f : Lp ℂ 2 μ) : I f = ∫ w, f w ∂μ := by
    change (ContinuousLinearMap.mul ℂ ℂ).lpPairing μ 2 2
      ((memLp_const (1 : ℂ)).toLp _) f = _
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    apply integral_congr_ae
    filter_upwards [MemLp.coeFn_toLp (memLp_const (μ := μ) (p := 2) (1 : ℂ))] with w hw
    change (((memLp_const (μ := μ) (p := 2) (1 : ℂ)).toLp _) : Lp ℂ 2 μ) w * f w = f w
    rw [hw, one_mul]
  apply ((differentiableOn_const (c := diskAverage z r id)).add
    (((I.comp P).differentiable.comp_differentiableOn hu).const_smul ((μ.real univ)⁻¹ : ℝ))).congr
  intro t ht
  have hid : Integrable (id : ℂ → ℂ) μ := continuous_id.continuousOn.integrableOn_compact (isCompact_closedBall z r)
  have hp : Integrable (cauchyPotential (K.indicator (u t))) μ :=
    ((Lp.memLp (P (u t))).integrable (by norm_num)).congr (hP (u t))
  rw [he t ht]
  change diskAverage z r (fun w => id w + cauchyPotential (K.indicator (u t)) w) =
    diskAverage z r id + (μ.real univ)⁻¹ • I (P (u t))
  change (⨍ w, id w + cauchyPotential (K.indicator (u t)) w ∂μ) =
    (⨍ w, id w ∂μ) + (μ.real univ)⁻¹ • I (P (u t))
  rw [average_fun_add hid hp, hI, integral_congr_ae (hP (u t))]
  rw [average_eq, average_eq]

private theorem diskAverage_norm_le {f : ℂ → ℂ} {z : ℂ} {r B : ℝ} (hr : 0 < r)
    (hb : ∀ w ∈ closedBall z r, ‖f w‖ ≤ B) : ‖diskAverage z r f‖ ≤ B := by
  let μ := planeArea.restrict (closedBall z r)
  have htop : μ univ < (∞ : ℝ≥0∞) := by
    simp only [μ, Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact (isCompact_closedBall _ _).measure_lt_top
  have hpos : 0 < μ univ := by
    simpa [μ] using measure_closedBall_pos planeArea z hr
  have : IsFiniteMeasure μ := ⟨htop⟩
  have hreal : 0 < μ.real univ := ENNReal.toReal_pos hpos.ne' htop.ne
  change ‖average μ f‖ ≤ B
  rw [average_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hreal.le)]
  exact (mul_le_mul_of_nonneg_left
    (norm_integral_le_of_norm_le_const ((ae_restrict_mem measurableSet_closedBall).mono hb))
    (inv_nonneg.mpr hreal.le)).trans_eq (by field_simp; ring)

private def radius (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private theorem radius_pos (n : ℕ) : 0 < radius n := by unfold radius; positivity

private theorem radius_le (n : ℕ) : radius n ≤ 1 := by
  unfold radius
  exact div_le_one_of_le₀ (by nlinarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)

private theorem diskAverage_tendsto {f : ℂ → ℂ} (hf : Continuous f) (z : ℂ) :
    Tendsto (fun n => diskAverage z (radius n) f) atTop (𝓝 (f z)) := by
  have hR : Tendsto radius atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, hmem⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x := z)) (ε / 2) (by positivity)
  filter_upwards [hR.eventually_lt_const hδ] with n hn
  have htop := (isCompact_closedBall z (radius n)).measure_lt_top (μ := planeArea)
  have hpos := measure_closedBall_pos planeArea z (radius_pos n)
  rw [dist_eq_norm, ← setAverage_const hpos.ne' htop.ne (f z)]
  rw [show diskAverage z (radius n) f = ⨍ w in closedBall z (radius n), f w ∂planeArea from rfl,
    ← setAverage_sub (hf.continuousOn.integrableOn_compact (isCompact_closedBall z (radius n)))
      (integrableOn_const htop.ne)]
  change ‖diskAverage z (radius n) (f - fun _ => f z)‖ < ε
  refine (diskAverage_norm_le (radius_pos n) (B := ε / 2) (fun w hw => ?_)).trans_lt (by linarith)
  simpa only [dist_eq_norm, Pi.sub_apply] using (hmem ((mem_closedBall.mp hw).trans_lt hn)).le

private theorem homeomorph_norm_le {h : ℂ ≃ₜ ℂ} {R B : ℝ} (hR : 0 < R)
    (hb : ∀ w ∈ sphere (0 : ℂ) R, ‖h w‖ ≤ B) :
    ∀ w ∈ closedBall (0 : ℂ) R, ‖h w‖ ≤ B := by
  obtain ⟨w, hw, hmax⟩ := (isCompact_closedBall (0 : ℂ) R).exists_isMaxOn
    ⟨0, mem_closedBall_self hR.le⟩ h.continuous.norm.continuousOn
  have hsubset : h '' closedBall (0 : ℂ) R ⊆ closedBall (0 : ℂ) ‖h w‖ := by
    rintro _ ⟨v, hv, rfl⟩
    simpa [mem_closedBall, dist_zero_right] using hmax hv
  have hs : w ∈ sphere (0 : ℂ) R := by
    refine mem_sphere.mpr (le_antisymm (mem_closedBall.mp hw) ?_)
    by_contra! hlt
    have hopen := h.isOpenMap (ball (0 : ℂ) R) isOpen_ball
    have hinside : h w ∈ interior (closedBall (0 : ℂ) ‖h w‖) :=
      interior_maximal ((image_mono ball_subset_closedBall).trans hsubset) hopen
        (mem_image_of_mem _ hlt)
    rw [interior_closedBall', mem_ball, dist_zero_right] at hinside
    exact lt_irrefl _ hinside
  exact fun v hv => (hmax hv).trans (hb w hs)

private theorem boundary_potential_bound {K : Set ℂ} (hK : IsCompact K)
    {r : ℝ} (hr : K ⊆ closedBall (0 : ℂ) r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : L2) (z : ℂ), z ∈ sphere (0 : ℂ) (r + 1) →
      ‖cauchyPotential (K.indicator f) z‖ ≤ C * ‖f‖ := by
  let μ := planeArea.restrict K
  have : IsFiniteMeasure μ := ⟨by
    simpa [μ, Measure.restrict_apply MeasurableSet.univ] using hK.measure_lt_top (μ := planeArea)⟩
  let P := (ContinuousLinearMap.mul ℂ ℂ).lpPairing μ 2 2
  let c : ℂ → ℂ := fun _ => (Real.pi⁻¹ : ℝ)
  let hc : MemLp c 2 μ := memLp_const _
  refine ⟨‖P‖ * ‖hc.toLp c‖, by positivity, ?_⟩
  intro f z hz
  let k : ℂ → ℂ := fun w => cauchyKernel (z - w)
  have hkB : ∀ᵐ w ∂μ, ‖k w‖ ≤ ‖c w‖ := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with w hw
    have hzw : 1 ≤ ‖z - w‖ := by
      have hz' : ‖z‖ = r + 1 := by simpa [mem_sphere, dist_zero_right] using hz
      have hw' : ‖w‖ ≤ r := by simpa [mem_closedBall, dist_zero_right] using hr hw
      linarith [norm_sub_norm_le z w]
    change ‖1 / ((Real.pi : ℂ) * (z - w))‖ ≤ ‖(↑(Real.pi⁻¹) : ℂ)‖
    rw [norm_div, norm_one, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Real.norm_of_nonneg (inv_nonneg.mpr Real.pi_pos.le),
      ← one_div]
    exact one_div_le_one_div_of_le Real.pi_pos (by nlinarith [Real.pi_pos.le])
  have hkM : AEStronglyMeasurable k μ := (measurable_cauchyKernel.comp (show Measurable (fun w : ℂ => z - w) by fun_prop)).aestronglyMeasurable
  have hk : MemLp k 2 μ := hc.mono hkM hkB
  have hf : MemLp (⇑f) 2 μ := (Lp.memLp f).restrict K
  have hkN : ‖hk.toLp k‖ ≤ ‖hc.toLp c‖ := by
    rw [Lp.norm_toLp, Lp.norm_toLp]
    exact ENNReal.toReal_mono hc.eLpNorm_ne_top (eLpNorm_mono_ae hkM hkB)
  have hfN : ‖hf.toLp (⇑f)‖ ≤ ‖f‖ := by
    rw [Lp.norm_toLp, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.memLp f).eLpNorm_ne_top
      (eLpNorm_mono_measure _ Measure.restrict_le_self)
  have he : P (hf.toLp _) (hk.toLp _) = cauchyPotential (K.indicator f) z := by
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    unfold cauchyPotential
    have heq : K.indicator (fun w => f w * k w) = fun w => K.indicator f w * k w := by
      funext w
      by_cases hw : w ∈ K <;> simp [hw]
    change _ = ∫ w, K.indicator f w * k w ∂planeArea
    rw [← heq, integral_indicator hK.measurableSet]
    apply integral_congr_ae
    filter_upwards [MemLp.coeFn_toLp hf, MemLp.coeFn_toLp hk] with w hw hw'
    change (hf.toLp _ : Lp ℂ 2 μ) w * (hk.toLp _ : Lp ℂ 2 μ) w = f w * k w
    rw [hw, hw']
  rw [← he]
  calc
    ‖P (hf.toLp _) (hk.toLp _)‖ ≤ ‖P (hf.toLp _)‖ * ‖hk.toLp _‖ := (P _).le_opNorm _
    _ ≤ (‖P‖ * ‖f‖) * ‖hc.toLp _‖ := by
      gcongr
      exact (P.le_opNorm _).trans (by gcongr)
    _ = _ := by ring

/-- Cauchy estimates give equicontinuity on a smaller disk, so compactness
upgrades pointwise convergence to uniform convergence there. -/
private theorem differentiableAt_of_bounded_approximants {F : ℕ → ℂ → ℂ}
    {f : ℂ → ℂ} {t : ℂ} {R M : ℝ} (hR : 0 < R)
    (hF : ∀ n, DifferentiableOn ℂ (F n) (closedBall t R))
    (hM : ∀ n x, x ∈ closedBall t R → ‖F n x‖ ≤ M)
    (hlim : ∀ x ∈ closedBall t R, Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    DifferentiableAt ℂ f t := by
  let K := closedBall t (R / 3)
  let U := ball t R
  have hK : IsCompact K := isCompact_closedBall _ _
  have hKU : K ⊆ U := closedBall_subset_ball (by linarith)
  have hdiff (n : ℕ) : DifferentiableOn ℂ (F n) U := (hF n).mono ball_subset_closedBall
  have hR' : 0 < R / 3 := by positivity
  have hM0 := (norm_nonneg _).trans (hM 0 t (mem_closedBall_self hR.le))
  let L : ℝ≥0 := ⟨M / (R / 3), div_nonneg hM0 hR'.le⟩
  have hlip (n : ℕ) : LipschitzOnWith L (F n) K := by
    refine (convex_closedBall t (R / 3)).lipschitzOnWith_of_nnnorm_deriv_le
      (fun x hx => (hdiff n).differentiableAt (isOpen_ball.mem_nhds (hKU hx))) (fun x hx => ?_)
    have hsub : closedBall x (R / 3) ⊆ U := closedBall_subset_ball'
      (show R / 3 + dist x t < R by linarith [mem_closedBall.mp hx])
    change ‖deriv (F n) x‖ ≤ M / (R / 3)
    rw [← Complex.cderiv_eq_deriv isOpen_ball (hdiff n) hR' hsub]
    exact Complex.norm_cderiv_le hR' fun w hw => hM n w
      (ball_subset_closedBall (hsub (sphere_subset_closedBall hw)))
  have heq : EquicontinuousOn F K :=
    (LipschitzOnWith.uniformEquicontinuousOn F L hlip).equicontinuousOn
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hconv : TendstoUniformlyOn F f atTop K := by
    have hpoint : Tendsto (K.domRestrict ∘ F) atTop (𝓝 (K.domRestrict f)) :=
      tendsto_pi_nhds.mpr fun x => hlim x (ball_subset_closedBall (hKU x.property))
    have hunif := (((equicontinuous_restrict_iff F).mpr heq).tendsto_uniformFun_iff_pi
      atTop (K.domRestrict f)).mpr hpoint
    exact tendstoUniformlyOn_iff_restrict.mpr (UniformFun.tendsto_iff_tendstoUniformly.mp hunif)
  have hsub : ball t (R / 3) ⊆ K := ball_subset_closedBall
  have hhol := (hconv.mono hsub).tendstoLocallyUniformlyOn.differentiableOn
    (Eventually.of_forall fun n => (hdiff n).mono (hsub.trans hKU)) isOpen_ball
  exact hhol.differentiableAt (ball_mem_nhds t hR')

private theorem differentiable_principal (K : Set ℂ) (hK : IsCompact K)
    {D : Set ℂ} (hD : IsOpen D) {u : ℂ → L2} {h : ℂ → (ℂ ≃ₜ ℂ)}
    (hu : DifferentiableOn ℂ u D)
    (he : ∀ t ∈ D, ∀ z, h t z = z + cauchyPotential (K.indicator (u t)) z)
    (z : ℂ) : DifferentiableOn ℂ (fun t => h t z) D := by
  intro t ht
  obtain ⟨R₀, hR₀, hball⟩ := Metric.isOpen_iff.mp hD t ht
  let R := R₀ / 2
  have hR : 0 < R := by dsimp [R]; positivity
  have hsub : closedBall t R ⊆ D :=
    (closedBall_subset_ball (show R < R₀ by dsimp [R]; linarith)).trans hball
  obtain ⟨r₀, hr₀⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  let r := max r₀ (‖z‖ + 1)
  have hr : K ⊆ closedBall (0 : ℂ) r := hr₀.trans (closedBall_subset_closedBall (le_max_left _ _))
  obtain ⟨C, hC, hc⟩ := boundary_potential_bound hK hr
  obtain ⟨m, hm, hmax⟩ := (isCompact_closedBall t R).exists_isMaxOn
    ⟨t, mem_closedBall_self hR.le⟩ (hu.continuousOn.norm.mono hsub)
  have hpos : 0 < r + 1 := by dsimp [r]; linarith [le_max_right r₀ (‖z‖ + 1), norm_nonneg z]
  have hb (s : ℂ) (hs : s ∈ closedBall t R) :
      ∀ w ∈ closedBall (0 : ℂ) (r + 1), ‖h s w‖ ≤ r + 1 + C * ‖u m‖ := by
    apply homeomorph_norm_le hpos
    intro w hw
    rw [he s (hsub hs) w]
    have hw' : ‖w‖ = r + 1 := by simpa [mem_sphere, dist_zero_right] using hw
    exact (norm_add_le _ _).trans (by
      rw [hw']
      exact add_le_add_right ((hc (u s) w hw).trans
        (mul_le_mul_of_nonneg_left (hmax hs) hC)) _)
  let F (n : ℕ) (s : ℂ) := diskAverage z (radius n) (h s)
  apply DifferentiableAt.differentiableWithinAt
  refine differentiableAt_of_bounded_approximants (F := F) (M := r + 1 + C * ‖u m‖) hR ?_ ?_ ?_
  · intro n
    exact (differentiable_diskAverage K hK hu (fun s hs => funext (he s hs)) z (radius n)).mono hsub
  · intro n s hs
    refine diskAverage_norm_le (radius_pos n) (fun w hw => hb s hs w ?_)
    rw [mem_closedBall, dist_zero_right]
    have hw' := mem_closedBall.mp hw
    rw [dist_eq_norm] at hw'
    linarith [norm_sub_norm_le w z, radius_le n, le_max_right r₀ (‖z‖ + 1)]
  · exact fun s _ => diskAverage_tendsto (h s).continuous z

open private potential_tendsTo_zero from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.PrincipalDerivative
open private equation_affine hasDerivAt_reciprocal_of_affine reciprocalAnalytic
  eventually_complexDifferentiable eventually_nonzero_homeomorph reciprocalAnalytic_symm
  positiveDegree_affineAtInfinity from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.SmoothIntegration

private def normalize (h : ℂ ≃ₜ ℂ) (a : ℂ) (ha : a ≠ 0) : ℂ ≃ₜ ℂ :=
  let c := a / (h a - h 0)
  (h.trans (Homeomorph.subRight (h 0))).trans
    (Homeomorph.mulLeft₀ c (div_ne_zero ha (sub_ne_zero.mpr (fun e => ha (h.injective e)))))

private theorem normalize_properties {h : ℂ ≃ₜ ℂ} {v β : ℂ → ℂ} {a : ℂ} (ha : a ≠ 0)
    (hv : ContDiff ℝ ∞ v) (hvc : HasCompactSupport v) (hc : HasCompactSupport β)
    (hh : ∀ z, h z = z + cauchyPotential v z) (hs : SphereSmooth h)
    (he : ∀ z, dbar h z = β z * dz h z) :
    let H := normalize h a ha
    SphereSmooth H ∧ PositiveDegree H ∧ AnalyticAt ℂ (reciprocal H) 0 ∧
      H 0 = 0 ∧ H a = a ∧ (∀ z, dbar H z = β z * dz H z) := by
  let H := normalize h a ha
  let c := a / (h a - h 0)
  have hsep : h a - h 0 ≠ 0 := sub_ne_zero.mpr fun e => ha (h.injective e)
  have hcn : c ≠ 0 := div_ne_zero ha hsep
  have hH (z : ℂ) : H z = c * (h z - h 0) := rfl
  have hHinv (z : ℂ) : H.symm z = h.symm (c⁻¹ * z + h 0) := rfl
  have hHf : ContDiff ℝ ∞ H := contDiff_const.mul (hs.1.sub contDiff_const)
  have hHs : ContDiff ℝ ∞ H.symm :=
    hs.2.1.comp ((contDiff_const.mul contDiff_id).add contDiff_const)
  have hHe : ∀ z, dbar H z = β z * dz H z :=
    equation_affine (hs.1.differentiable (by simp)) he c (h 0)
  let q (z : ℂ) := c * (cauchyPotential v z - h 0)
  have hHaff (z : ℂ) : H z = c * z + q z := by rw [hH, hh z]; dsimp [q]; ring
  have hq : Tendsto q (cocompact ℂ) (𝓝 (c * (0 - h 0))) :=
    ((potential_tendsTo_zero hv hvc).sub tendsto_const_nhds).const_mul c
  have hdc := hasDerivAt_reciprocal_of_affine hcn hHaff hq
  have hAc := reciprocalAnalytic hdc
    ((eventually_complexDifferentiable hHf hc hHe).and (eventually_nonzero_homeomorph H))
  have hAi := reciprocalAnalytic_symm H hAc (by rw [hdc.deriv]; exact inv_ne_zero hcn)
  have hqcont : Continuous q := continuous_const.mul
    ((YeChenExp.cauchyPotential_smooth v hv hvc).continuous.sub continuous_const)
  obtain ⟨B, hB⟩ := (hqcont.norm.max continuous_const).exists_forall_ge' 0
    ((hq.norm.eventually_lt_const (lt_add_one ‖c * (0 - h 0)‖)).mono
      (fun _ h => (max_eq_right h.le).le.trans (le_max_right _ _)))
  refine ⟨⟨hHf, hHs, hAc.contDiffAt.restrict_scalars ℝ, hAi.contDiffAt.restrict_scalars ℝ⟩,
    positiveDegree_affineAtInfinity H hcn q hHaff (fun z => (le_max_left _ _).trans (hB z)),
    hAc, ?_, ?_, hHe⟩
  · change H 0 = 0
    rw [hH, sub_self, mul_zero]
  · change H a = a
    rw [hH, show c = a / (h a - h 0) from rfl, div_mul_cancel₀ _ hsep]

private def PrincipalData (β : ℂ → ℂ) (u : L2) (v : ℂ → ℂ) (h : ℂ ≃ₜ ℂ) : Prop :=
  ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ (v =ᵐ[planeArea] u) ∧
  (∀ z, h z = z + cauchyPotential v z) ∧ SphereSmooth h ∧ PositiveDegree h ∧
  AnalyticAt ℂ (reciprocal h) 0 ∧ HasDerivAt (reciprocal h) 1 0 ∧
  (∀ z, dbar h z = β z * dz h z)

theorem smoothParameter : Specs.YeChenExp.SmoothParameter.smoothParameter_type := by
  classical
  intro ν a hν hνc ha
  let D := {t : ℂ | ‖t‖ * coefficientNorm ν < 1}
  change ∃ (u : ℂ → L2) (v : ℂ → ℂ → ℂ) (h H : ℂ → (ℂ ≃ₜ ℂ)), _
  have hD : IsOpen D := isOpen_lt (continuous_norm.mul continuous_const) continuous_const
  let β (t : ℂ) (z : ℂ) := t * ν z
  have hβ (t : ℂ) : ContDiff ℝ ∞ (β t) := contDiff_const.mul hν
  have hβc (t : ℂ) : HasCompactSupport (β t) := HasCompactSupport.mul_left hνc
  have hnorm (t : ℂ) : coefficientNorm (β t) = ‖t‖ * coefficientNorm ν := by
    change (eLpNorm (t • ν) (∞ : ℝ≥0∞) planeArea).toReal = _
    rw [eLpNorm_const_smul, ENNReal.toReal_mul, toReal_enorm]
    rfl
  obtain ⟨u, hu, hus⟩ := YeChenExp.Resolvent.holomorphic ν hν hνc
  have hex (t : ℂ) : ∃ v h, t ∈ D → PrincipalData (β t) (u t) v h := by
    by_cases ht : t ∈ D
    · have hk : coefficientNorm (β t) < 1 := (hnorm t).trans_lt ht
      obtain ⟨w, v, h, _, hws, hv, hvc, hvw, hh, _, hs, _, hdeg, _, hA, hd, _, _, _, he, _⟩ :=
        YeChenExp.smoothIntegration (β t) (coefficientNorm (β t))
          (hβ t) (hβc t) le_rfl hk
      have heq := (hus t ht).2 w hws
      exact ⟨v, h, fun _ => ⟨hv, hvc, heq ▸ hvw, hh, hs, hdeg, hA, hd, he⟩⟩
    · exact ⟨0, Homeomorph.refl ℂ, fun hf => (ht hf).elim⟩
  choose v h hh using hex
  let H (t : ℂ) := normalize (h t) a ha
  have hrep (t : ℂ) (ht : t ∈ D) (z : ℂ) :
      h t z = z + cauchyPotential ((tsupport ν).indicator (u t)) z := by
    obtain ⟨_, _, hvu, hp, _⟩ := hh t ht
    have he : (v t) =ᵐ[planeArea] (tsupport ν).indicator (u t) := by
      filter_upwards [hvu, (hus t ht).1] with w hw hsol
      by_cases hw' : w ∈ tsupport ν
      · simpa [hw'] using hw
      · have hzero := image_eq_zero_of_notMem_tsupport hw'
        rw [indicator_of_notMem hw', hw, hsol, show t * ν w = 0 by simp [hzero]]
        simp
    rw [hp, potential_congr he]
  have hhol := differentiable_principal (tsupport ν) hνc hD hu hrep
  refine ⟨u, v, h, H, hu, hhol, ?_, ?_⟩
  · intro z
    have hsep (t : ℂ) (_ : t ∈ D) : h t a - h t 0 ≠ 0 :=
      sub_ne_zero.mpr fun e => ha ((h t).injective e)
    exact ((DifferentiableOn.div (differentiableOn_const (c := a)) ((hhol a).sub (hhol 0)) hsep).mul
      ((hhol z).sub (hhol 0)))
  · intro t ht
    obtain ⟨hv, hvc, hvu, hp, hs, hdeg, hA, hd, he⟩ := hh t ht
    obtain ⟨hHs, hHdeg, hHA, h0, hHa, hHe⟩ := normalize_properties ha hv hvc (hβc t) hp hs he
    exact ⟨(hus t ht).1, hv, hvc, hvu, hp, fun _ => rfl, hs, hHs, hdeg,
      hHdeg, hA, hd, hHA, h0, hHa, rfl, he, hHe⟩

end YeChenExp.SmoothParameter
