import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Transition
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.WeakIntegration
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Weyl
import Batteries.Tactic.OpenPrivate

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology ComplexConjugate

namespace YeChenExp

open Specs.YeChenExp.Transition
open WeakCoordinates (columns weak_source_chain)

open private isOpen_chartMapDomain chartMap_mem_symm chartMap_symm_apply
  fderiv_chartMap_comp ae_classical_beltrami det_wirtinger inverse_wirtinger
  det_mul_of_comp_eq_id from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.SmoothEnergy
open private chart_map_continuous chart_uniform_limit weak_gradient_mono
  from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.WeakPass
open private columns_wirtinger fderiv_apply_zero_off uniform_comp_on_compact from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.WeakCoordinates

private def chartHomeomorph (H : Sphere ≃ₜ Sphere) (c d : SphereChart) :
    OpenPartialHomeomorph ℂ ℂ where
  toFun := chartMap H c d
  invFun := chartMap H.symm d c
  source := chartMapDomain H c d
  target := chartMapDomain H.symm d c
  map_source' := fun _ => chartMap_mem_symm
  map_target' := fun _ => chartMap_mem_symm (H := H.symm)
  left_inv' := fun _ => chartMap_symm_apply
  right_inv' := fun _ => chartMap_symm_apply (H := H.symm)
  open_source := isOpen_chartMapDomain H c d
  open_target := isOpen_chartMapDomain H.symm d c
  continuousOn_toFun := chart_map_continuous H.continuous c d
  continuousOn_invFun := chart_map_continuous H.symm.continuous d c

private theorem integrable_weak_pairing {U K : Set ℂ} {f a : ℂ → ℂ}
    (hf : LocallyIntegrableOn f U planeArea) (hK : IsCompact K) (hKU : K ⊆ U)
    (ha : ContinuousOn a K) (hs : Function.support a ⊆ K) :
    Integrable (fun z => f z * a z) planeArea := by
  apply (integrableOn_iff_integrable_of_support_subset (s := K) ?_).mp
    ((hf.integrableOn_compact_subset hKU hK).mul_continuousOn ha hK)
  intro z hz
  exact hs (fun h => hz (by simp [h]))

private theorem gradient_hasWeakDbar {U : Set ℂ} {g dx dy : ℂ → ℂ}
    (hg : HasWeakGradientOn U g dx dy) :
    HasWeakDbarOn U g (fun z => wirtingerBar (dx z) (dy z)) := by
  obtain ⟨_, _, _, ⟨hU, hgi, hxi, hx⟩, ⟨_, _, hyi, hy⟩⟩ := hg
  have hloc : LocallyIntegrableOn (fun z => (dx z + Complex.I * dy z) * (2 : ℂ)⁻¹)
      U planeArea :=
    (hxi.add (hyi.continuousOn_mul continuousOn_const hU.isLocallyClosed)).mul_continuousOn
      continuousOn_const hU.isLocallyClosed
  refine ⟨hU, hgi, by simpa only [wirtingerBar, Specs.YeChenExp.WeakData.wirtingerBar,
    div_eq_mul_inv] using hloc, ?_⟩
  intro φ hφ
  let a (v : ℂ) (z : ℂ) := fderiv ℝ φ z v
  have ha (v : ℂ) : Continuous (a v) :=
    (hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hs (v : ℂ) : Function.support (a v) ⊆ tsupport φ :=
    fun z hz => by
      by_contra h
      exact hz (fderiv_apply_zero_off h v)
  have h1 := (integrable_weak_pairing hxi hφ.2.1 hφ.2.2
    hφ.1.continuous.continuousOn (subset_tsupport φ)).integrableOn (s := U)
  have h2 := (integrable_weak_pairing hyi hφ.2.1 hφ.2.2
    hφ.1.continuous.continuousOn (subset_tsupport φ)).integrableOn (s := U)
  have h3 := (integrable_weak_pairing hgi hφ.2.1 hφ.2.2
    (ha 1).continuousOn (hs 1)).integrableOn (s := U)
  have h4 := (integrable_weak_pairing hgi hφ.2.1 hφ.2.2
    (ha Complex.I).continuousOn (hs Complex.I)).integrableOn (s := U)
  change (∫ z in U, wirtingerBar (dx z) (dy z) * φ z ∂planeArea) =
    -(∫ z in U, g z * wirtingerBar (a 1 z) (a Complex.I z) ∂planeArea)
  have expand (u x y : ℂ) :
      wirtingerBar x y * u = (x * u + Complex.I * (y * u)) / 2 := by
    unfold wirtingerBar Specs.YeChenExp.WeakData.wirtingerBar
    ring
  simp_rw [mul_comm (g _) (wirtingerBar _ _), expand,
    mul_comm (a _ _) (g _)]
  rw [integral_div, integral_div, integral_add h1 (h2.const_mul _),
    integral_add h3 (h4.const_mul _), integral_const_mul, integral_const_mul,
    hx φ hφ, hy φ hφ]
  ring

private theorem dbar_columns_comp (x y : ℂ) (B : ℂ →L[ℝ] ℂ) :
    wirtingerBar (columns x y (B 1)) (columns x y (B Complex.I)) =
      wirtinger x y * wirtingerBar (B 1) (B Complex.I) +
        wirtingerBar x y * conj (wirtinger (B 1) (B Complex.I)) := by
  rw [columns_wirtinger, columns_wirtinger]
  simp only [wirtinger, wirtingerBar,
    Specs.YeChenExp.WeakData.wirtinger, Specs.YeChenExp.WeakData.wirtingerBar,
    map_div₀, map_sub, map_mul, map_ofNat, Complex.conj_I]
  ring

open private pairing_bound uniform_pairing memLp_on_open from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.WeakPass

theorem transition_error_tendsto_zero : transition_error_tendsto_zero_type := by
  intro β k b c K p hb _ happrox hp
  let μ := planeArea.restrict K
  let B := beltramiInChart c β
  let A n := beltramiInChart c (b n)
  have hA (n : ℕ) : AEMeasurable (A n) planeArea :=
    (beltrami_chart_measurable c _).mpr (happrox.1 n).1.continuous.aemeasurable
  have hB : AEMeasurable B planeArea :=
    aemeasurable_of_tendsto_metrizable_ae' hA (happrox.2.1 c)
  have hA' (n : ℕ) : ∀ᵐ z ∂planeArea, ‖A n z‖ ≤ k :=
    (beltrami_chart_bound c _ k).mpr (Eventually.of_forall (happrox.1 n).2.2)
  have hB' : ∀ᵐ z ∂planeArea, ‖B z‖ ≤ k := (beltrami_chart_bound c _ k).mpr hb
  have hk0 : 0 ≤ k := (hB'.exists).elim (fun z hz => (norm_nonneg _).trans hz)
  have hfinite : (∫⁻ z, ENNReal.ofReal (‖p z‖ ^ 2) ∂μ) ≠ ⊤ := by
    have hf := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top
      (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by simp : (2 : ℝ≥0∞) ≠ ⊤) hp.eLpNorm_lt_top
    simpa only [ENNReal.toReal_ofNat, ENNReal.rpow_two, ← ofReal_norm,
      ENNReal.ofReal_pow (norm_nonneg _)] using hf.ne
  have hlim : Tendsto (fun n => ∫⁻ z, ENNReal.ofReal
      (‖p z‖ ^ 2 * ‖B z - A n z‖ ^ 2) ∂μ) atTop (𝓝 0) := by
    rw [← lintegral_zero (μ := μ)]
    refine tendsto_lintegral_of_dominated_convergence'
        (μ := μ) (f := fun _ => 0)
        (F := fun n z => ENNReal.ofReal (‖p z‖ ^ 2 * ‖B z - A n z‖ ^ 2))
        (fun z => ENNReal.ofReal ((2 * k) ^ 2) * ENNReal.ofReal (‖p z‖ ^ 2))
        (fun n => ((hp.aemeasurable.norm.pow_const _).mul
          ((hB.restrict.sub (hA n).restrict).norm.pow_const _)).ennreal_ofReal)
        (fun n => ?_) ?_ ?_
    · filter_upwards [ae_restrict_of_ae hB', ae_restrict_of_ae (hA' n)] with z hz hw
      rw [← ENNReal.ofReal_mul (sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (by
        rw [mul_comm ((2 * k) ^ 2)]
        gcongr
        exact (norm_sub_le _ _).trans (by linarith))
    · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfinite
    · filter_upwards [ae_restrict_of_ae (happrox.2.1 c)] with z hz
      have h : Tendsto (fun n => B z - A n z) atTop (𝓝 (B z - B z)) :=
        tendsto_const_nhds.sub hz
      simpa only [Function.comp_def, sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
        mul_zero, ENNReal.ofReal_zero] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_const_nhds.mul (h.norm.pow 2) :
          Tendsto (fun n => ‖p z‖ ^ 2 * ‖B z - A n z‖ ^ 2) atTop
            (𝓝 (‖p z‖ ^ 2 * ‖B z - B z‖ ^ 2)))
  simpa [B, A, μ] using ENNReal.Tendsto.const_mul hlim
    (a := ENNReal.ofReal ((1 - k ^ 2)⁻¹)) (Or.inr ENNReal.ofReal_ne_top)

theorem smooth_transition_estimate : smooth_transition_estimate_type := by
  intro H b β k c d U V K g dx dy hH hSol hb hk hg hgrad heq hV hK hKU hdom hmap
  let e := chartHomeomorph H c d
  let E := e.symm.restrOpen V hV
  have hsource : E.source = V := by
    rw [OpenPartialHomeomorph.restrOpen_source]
    exact inter_eq_right.mpr hdom
  have htarget : E.target ⊆ K := by
    intro z hz
    have hzV : E.symm z ∈ V := hsource ▸ E.map_target hz
    have hh := hmap hzV
    change E (E.symm z) ∈ K at hh
    rwa [E.right_inv hz] at hh
  have htarget' : E.target ⊆ e.source := by
    intro z hz
    have h : E.symm z ∈ e.target := hdom (hsource ▸ E.map_target hz)
    exact E.right_inv hz ▸ e.map_target h
  have hs : ContDiffOn ℝ ∞ E E.source := (hH.2 d c).mono (hsource ▸ hdom)
  have hs' : ContDiffOn ℝ ∞ E.symm E.target := (hH.1 c d).mono htarget'
  have hgrad' := weak_source_chain E hs hs' (hg.mono (htarget.trans hKU))
    (weak_gradient_mono E.open_target (htarget.trans hKU) hgrad)
  let q w := wirtingerBar
    (columns (dx (e.symm w)) (dy (e.symm w)) (fderiv ℝ (e.symm : ℂ → ℂ) w 1))
    (columns (dx (e.symm w)) (dy (e.symm w)) (fderiv ℝ (e.symm : ℂ → ℂ) w Complex.I))
  have hq : HasWeakDbarOn E.source (g ∘ chartMap H.symm d c) q :=
    gradient_hasWeakDbar hgrad'
  refine ⟨q, hsource ▸ hq, ?_⟩
  have him : e '' E.target = V := by
    change E.symm '' E.target = V
    exact E.symm.image_source_eq_target.trans hsource
  let A z := fderiv ℝ (e : ℂ → ℂ) z
  let B z := fderiv ℝ (e.symm : ℂ → ℂ) (e z)
  have hd z (hz : z ∈ E.target) : HasFDerivWithinAt (e : ℂ → ℂ) (A z) E.target z :=
    ((hs'.differentiableOn (by simp) z hz).differentiableAt
      (E.open_target.mem_nhds hz)).hasFDerivAt.hasFDerivWithinAt
  -- Integrate on the preimage of V, where the weak equation for g holds.
  rw [← him, lintegral_image_eq_lintegral_abs_det_fderiv_mul planeArea
    E.open_target.measurableSet hd E.symm.injOn]
  let C : ℝ := (1 - k ^ 2)⁻¹
  let F z := ENNReal.ofReal
    (‖wirtinger (dx z) (dy z)‖ ^ 2 * ‖beltramiInChart c β z - beltramiInChart c b z‖ ^ 2)
  change _ ≤ ENNReal.ofReal C * ∫⁻ z in K, F z ∂planeArea
  refine le_trans ?_ (mul_le_mul_right (lintegral_mono_set htarget) _)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (μ := planeArea) E.open_target.measurableSet,
    ae_mono (Measure.restrict_mono htarget' le_rfl) (ae_classical_beltrami hH hSol c d),
    ae_mono (Measure.restrict_mono (htarget.trans hKU) le_rfl) heq,
    ae_restrict_of_ae ((beltrami_chart_bound c b k).mpr hb)] with z hz hbz hβz hbound
  let a := wirtinger (A z 1) (A z Complex.I)
  let p := wirtinger (dx z) (dy z)
  let J := (A z).det
  change wirtingerBar (A z 1) (A z Complex.I) = beltramiInChart c b z * a at hbz
  have hcomp : (B z).comp (A z) = ContinuousLinearMap.id ℝ ℂ :=
    fderiv_chartMap_comp hH (htarget' hz)
  have hJne : J ≠ 0 := by
    intro hzero
    have h := det_mul_of_comp_eq_id hcomp
    change _ * J = 1 at h
    simp [hzero] at h
  have hJ : J = (1 - ‖beltramiInChart c b z‖ ^ 2) * ‖a‖ ^ 2 := by
    rw [show J = (A z).det from rfl, det_wirtinger]
    change ‖a‖ ^ 2 - ‖wirtingerBar (A z 1) (A z Complex.I)‖ ^ 2 = _
    rw [hbz, norm_mul]
    ring
  have hδ : 0 < 1 - k ^ 2 := by nlinarith [norm_nonneg (beltramiInChart c b z)]
  have hJlower : (1 - k ^ 2) * ‖a‖ ^ 2 ≤ J := by
    rw [hJ]
    gcongr
  have hJpos : 0 < J := lt_of_le_of_ne (le_trans (mul_nonneg hδ.le (sq_nonneg _)) hJlower) hJne.symm
  obtain ⟨hBa, hBb⟩ := inverse_wirtinger hcomp hJpos
  change wirtinger ((B z) 1) ((B z) Complex.I) = conj a / (J : ℂ) at hBa
  change wirtingerBar ((B z) 1) ((B z) Complex.I) =
    -wirtingerBar (A z 1) (A z Complex.I) / (J : ℂ) at hBb
  change wirtingerBar (dx z) (dy z) = beltramiInChart c β z * p at hβz
  -- The two Beltrami terms cancel to the coefficient difference.
  have hqz : q (e z) = (beltramiInChart c β z - beltramiInChart c b z) * p * a / (J : ℂ) := by
    dsimp only [q]
    rw [e.left_inv (htarget' hz), dbar_columns_comp]
    change p * wirtingerBar (B z 1) (B z Complex.I) +
        wirtingerBar (dx z) (dy z) * conj (wirtinger (B z 1) (B z Complex.I)) = _
    rw [hBb, hBa, hβz, hbz, map_div₀, starRingEnd_self_apply, Complex.conj_ofReal]
    ring
  change ENNReal.ofReal |J| * ENNReal.ofReal (‖q (e z)‖ ^ 2) ≤ ENNReal.ofReal C * F z
  rw [abs_of_pos hJpos, ← ENNReal.ofReal_mul hJpos.le, ← ENNReal.ofReal_mul (inv_nonneg.mpr hδ.le)]
  apply ENNReal.ofReal_le_ofReal
  rw [hqz, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hJpos, norm_mul, norm_mul]
  calc
    _ = (‖p‖ ^ 2 * ‖beltramiInChart c β z - beltramiInChart c b z‖ ^ 2) *
        (‖a‖ ^ 2 / J) := by field_simp
    _ ≤ _ := by
      rw [mul_comm C]
      gcongr
      rw [show C = 1 / (1 - k ^ 2) by simp [C, one_div]]
      apply (le_div_iff₀ hδ).mpr
      rw [div_mul_eq_mul_div, div_le_iff₀ hJpos, one_mul, mul_comm]
      exact hJlower

private theorem weak_dbar_limit_zero {V : Set ℂ} {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    {q : ℕ → ℂ → ℂ} (hV : IsOpen V) (hK : IsCompact (closure V))
    (hf : ContinuousOn f (closure V))
    (hw : ∀ᶠ n in atTop, HasWeakDbarOn V (F n) (q n))
    (hF : TendstoUniformlyOn F f atTop V)
    (hq : Tendsto (fun n => ∫⁻ z in V, ENNReal.ofReal (‖q n z‖ ^ 2) ∂planeArea)
      atTop (𝓝 0)) :
    HasWeakDbarOn V f 0 := by
  refine ⟨hV, (hf.mono subset_closure).locallyIntegrableOn hV.measurableSet,
    locallyIntegrableOn_const _, ?_⟩
  intro φ hφ
  let ψ z := wirtingerBar (fderiv ℝ φ z 1) (fderiv ℝ φ z Complex.I)
  have hψ : Continuous ψ := by
    have h₁ := (hφ.1.continuous_fderiv (by simp)).clm_apply (g := fun _ => (1 : ℂ))
      continuous_const
    have h₂ := (hφ.1.continuous_fderiv (by simp)).clm_apply (g := fun _ => Complex.I)
      continuous_const
    exact (h₁.add (continuous_const.mul h₂)).div_const _
  have hright := uniform_pairing hV hK hf hψ (hw.mono fun _ hn => hn.2.1.aestronglyMeasurable) hF
  let μ := planeArea.restrict V
  have hn' : ∀ᶠ n in atTop, AEStronglyMeasurable (q n) μ :=
    hw.mono fun _ hn => hn.2.2.1.aestronglyMeasurable
  have hnorm : ∀ᶠ n in atTop, eLpNorm (q n) 2 μ =
      (∫⁻ z, ENNReal.ofReal (‖q n z‖ ^ 2) ∂μ) ^ (1 / 2 : ℝ) := by
    filter_upwards [hn'] with n hn
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) hn]
    have hpow (z : ℂ) := ENNReal.ofReal_pow (norm_nonneg (q n z)) 2
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two, ← ofReal_norm, hpow]
  have hnormlim : Tendsto (fun n => eLpNorm (q n) 2 μ) atTop (𝓝 0) := by
    refine Tendsto.congr' (hnorm.mono fun _ hn => hn.symm) ?_
    simpa using hq.ennrpow_const (1 / 2 : ℝ)
  have hmem : ∀ᶠ n in atTop, MemLp (q n) 2 μ :=
    (tendsto_order.mp hnormlim).2 ⊤ (by simp)
  have hφ2 := memLp_on_open hK hφ.1.continuous.continuousOn
  -- Cauchy–Schwarz makes the weak antiholomorphic term vanish against each test.
  have hleft : Tendsto (fun n => ∫ z in V, q n z * φ z ∂planeArea) atTop (𝓝 0) := by
    apply tendsto_iff_enorm_sub_tendsto_zero.mpr
    simp only [sub_zero]
    have hlim : Tendsto (fun n => eLpNorm (q n) 2 μ * eLpNorm φ 2 μ) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.mul_const hnormlim (Or.inr hφ2.eLpNorm_ne_top)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ => bot_le)
    exact hmem.mono fun _ hn => pairing_bound hn hφ2
  have he : (fun n => ∫ z in V, q n z * φ z ∂planeArea) =ᶠ[atTop]
      (fun n => -(∫ z in V, F n z * ψ z ∂planeArea)) :=
    hw.mono fun _ hn => hn.2.2.2 φ hφ
  have hh := tendsto_nhds_unique (hleft.congr' he) hright.neg
  simpa [ψ] using hh

theorem beltrami_transition : beltrami_transition_type := by
  intro β k b H G hb hk happrox hH _ hlim c d U g hUdom hg hgsol
  obtain ⟨dx, dy, hgrad, heq⟩ := hgsol
  let e := chartHomeomorph G c d
  let W := e '' U
  have hU : IsOpen U := hgrad.2.2.2.1.1
  have hW : IsOpen W := e.isOpen_image_of_subset_source hU hUdom
  have hWdom : W ⊆ e.target := by
    rintro _ ⟨z, hz, rfl⟩
    exact e.map_source (hUdom hz)
  have hWmap : MapsTo e.symm W U := by
    rintro _ ⟨z, hz, rfl⟩
    simpa only [e.left_inv (hUdom hz)] using hz
  refine ⟨hW, ?_⟩
  intro w hw
  obtain ⟨s, hs, hsub⟩ := Metric.isOpen_iff.mp hW w hw
  let r := s / 2
  have hr : 0 < r := half_pos hs
  let L := Metric.closedBall w r
  let V := Metric.ball w r
  have hL : IsCompact L := isCompact_closedBall _ _
  have hLW : L ⊆ W := (Metric.closedBall_subset_ball (half_lt_self hs)).trans hsub
  have hVL : closure V ⊆ L := closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall
  have hVc : IsCompact (closure V) := hL.of_isClosed_subset isClosed_closure hVL
  have hVL' : V ⊆ L := Metric.ball_subset_closedBall
  have hu : ContinuousOn e.symm L := e.continuousOn_invFun.mono (hLW.trans hWdom)
  have hmap : MapsTo e.symm L U := hWmap.mono_left hLW
  have himage := hL.image_of_continuousOn hu
  obtain ⟨ε, hε, hεU⟩ := himage.exists_cthickening_subset_open hU hmap.image_subset
  let K := Metric.cthickening ε (e.symm '' L)
  have hK : IsCompact K := by exact himage.cthickening
  let F n := g ∘ chartMap (H n).symm d c
  obtain ⟨hdom, hcharts, _⟩ := chart_uniform_limit G.symm.continuous hlim d c hL (hLW.trans hWdom)
  have hmaps : ∀ᶠ n in atTop, MapsTo (chartMap (H n).symm d c) L K := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hcharts ε hε] with n hn z hz
    exact Metric.mem_cthickening_of_dist_le _ _ _ _ (mem_image_of_mem _ hz)
      (by exact (dist_comm _ _).le.trans (hn z hz).le)
  have hF : TendstoUniformlyOn F (g ∘ e.symm) atTop V :=
    ((uniform_comp_on_compact hU hL hu hmap hg hcharts).2).mono hVL'
  let p z := wirtinger (dx z) (dy z)
  have hp : MemLp p 2 (planeArea.restrict K) := by
    have hx := hgrad.2.1 K hK hεU
    have hy := hgrad.2.2.1 K hK hεU
    simpa only [Pi.sub_apply, p, wirtinger, Specs.YeChenExp.WeakData.wirtinger, div_eq_mul_inv, mul_comm _ ((2 : ℂ)⁻¹)]
      using (hx.sub (hy.const_mul Complex.I)).const_mul ((2 : ℂ)⁻¹)
  let a n := ENNReal.ofReal ((1 - k ^ 2)⁻¹) *
    ∫⁻ z in K, ENNReal.ofReal (‖p z‖ ^ 2 *
      ‖beltramiInChart c β z - beltramiInChart c (b n) z‖ ^ 2) ∂planeArea
  have ha : Tendsto a atTop (𝓝 0) := transition_error_tendsto_zero β k b c K p hb hk happrox hp
  have hq (n : ℕ) : ∃ q,
      (L ⊆ chartMapDomain (H n).symm d c ∧ MapsTo (chartMap (H n).symm d c) L K) →
      HasWeakDbarOn V (F n) q ∧
        (∫⁻ z in V, ENNReal.ofReal (‖q z‖ ^ 2) ∂planeArea) ≤ a n := by
    by_cases hn : L ⊆ chartMapDomain (H n).symm d c ∧ MapsTo (chartMap (H n).symm d c) L K
    · obtain ⟨q, hq⟩ := smooth_transition_estimate (H n) (b n) β k c d U V K g dx dy
        (hH n).1 (hH n).2.2.2.2.2 (Eventually.of_forall (happrox.1 n).2.2) hk hg hgrad heq
        Metric.isOpen_ball hK hεU (hVL'.trans hn.1) (hn.2.mono_left hVL')
      exact ⟨q, fun _ => hq⟩
    · exact ⟨0, fun h => (hn h).elim⟩
  choose q hq using hq
  have hq' : ∀ᶠ n in atTop, HasWeakDbarOn V (F n) (q n) ∧
      (∫⁻ z in V, ENNReal.ofReal (‖q n z‖ ^ 2) ∂planeArea) ≤ a n := by
    filter_upwards [hdom, hmaps] with n hn hn'
    exact hq n ⟨hn, hn'⟩
  have hsmall := tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ha
    (Eventually.of_forall fun _ => bot_le) (hq'.mono fun _ hn => hn.2)
  have hcont := hg.comp hu hmap
  have hweak := weak_dbar_limit_zero Metric.isOpen_ball hVc (hcont.mono hVL)
    (hq'.mono fun _ hn => hn.1) hF hsmall
  exact (Weyl.holomorphic_of_continuous (hcont.mono hVL') hweak).2 w
    (Metric.mem_ball_self hr)

theorem normalized_beltrami_transition : normalized_beltrami_transition_type := by
  intro β k hβ hb hk
  obtain ⟨b, H, G, _, _, hb', hH, hG, _, hInv, _⟩ := weak_integration β k hβ hb hk
  exact ⟨G, hG, beltrami_transition β k b H G hb hk hb' hH hG hInv⟩

end YeChenExp
