import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTIntegratedCE
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
open MeasureTheory ProbabilityTheory Set Filter Metric
open scoped ContDiff Topology ENNReal
noncomputable section
namespace A056.OT.Dynamic
variable {n : ℕ} {a b s t : ℝ} {μ : Curve n a b} {K : Kernel ℝ (E n)} {v : Velocity n}

private abbrev joint (K : Kernel ℝ (E n)) (D : Set ℝ) :=
  Measure.compProd (volume.restrict D) K

private lemma strip_eq [IsMarkovKernel K] (hs : a < s) (ht : t < b) :
    joint K (Ioo s t) = (joint K (Icc a b)).restrict (Ioo s t ×ˢ univ) := by
  have sub : Ioo s t ⊆ Icc a b := fun r h => ⟨hs.le.trans h.1.le, h.2.le.trans ht.le⟩
  ext U hU
  unfold joint
  rw [Measure.restrict_apply hU, Measure.compProd_apply hU,
    Measure.compProd_apply (hU.inter (measurableSet_Ioo.prod .univ)),
    ← inter_eq_self_of_subset_left sub, ← Measure.restrict_restrict measurableSet_Ioo,
    ← lintegral_indicator measurableSet_Ioo]
  apply lintegral_congr
  intro r
  by_cases hr : r ∈ Ioo s t
  · simp [Set.preimage, hr, (sub hr).1, (sub hr).2]
  · simp [Set.preimage, hr]

private lemma vel_int [IsMarkovKernel K] (h : AdmissibleVelocity μ K v) :
    Integrable (fun z => ‖((1 : ℝ), v z)‖) (joint K (Icc a b)) := by
  have hv := h.2.1
  have hi : Integrable (fun z => ‖v z‖ ^ 2) (joint K (Icc a b)) := by
    refine ⟨(hv.norm.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simp only [Real.norm_eq_abs, abs_pow, abs_norm, joint]
    rw [Measure.lintegral_compProd (hv.norm.pow_const 2).ennreal_ofReal]
    exact h.2.2.1
  refine ((integrable_const (1 : ℝ)).add hi).mono' (measurable_const.prodMk hv).norm.aestronglyMeasurable
    (ae_of_all _ fun z => ?_)
  rw [Real.norm_of_nonneg (norm_nonneg _), Prod.norm_def, norm_one]
  simp only [Pi.add_apply]
  exact max_le (by nlinarith [sq_nonneg ‖v z‖]) (by nlinarith [sq_nonneg (‖v z‖ - 1)])

private def flux (v : Velocity n) (F : ℝ × E n → ℝ) (z : ℝ × E n) :=
  fderiv ℝ F z (1, v z)

private lemma flux_meas (hv : Measurable v) (F : ℝ × E n → ℝ) : Measurable (flux v F) := by
  unfold flux
  exact (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := ℝ × E n) (F := ℝ)).continuous.measurable.comp
    ((measurable_fderiv ℝ F).prodMk (measurable_const.prodMk hv))


private lemma extend_test [IsMarkovKernel K] (h : AdmissibleVelocity μ K v)
    (G : ℝ × E n → ℝ) (hg : ContDiff ℝ ∞ G)
    (hs : tsupport G ⊆ Ioo a b ×ˢ univ)
    {B : ℝ} (hb : ∀ z, ‖G z‖ ≤ B) (hi : Integrable (flux v G) (joint K (Icc a b))) :
    ∫ z, flux v G z ∂joint K (Icc a b) = 0 := by
  let χ : ContDiffBump (0 : ℝ × E n) := ⟨1, 2, one_pos, one_lt_two⟩
  have hc : ContDiff ℝ ∞ χ := χ.contDiff
  obtain ⟨C, hC⟩ := (χ.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (hc.continuous_fderiv (by simp))
  let cut (r : ℝ) := (⇑χ) ∘ (fun z : ℝ × E n => r • z)
  have hd (r : ℝ) : ContDiff ℝ ∞ (cut r) := hc.comp (by fun_prop)
  have hz (r : ℝ) (hr : 0 < r) :=
    h.2.2.2 (fun z => G z * cut r z) (hg.mul (hd r))
      ((χ.hasCompactSupport.comp_homeomorph (Homeomorph.smulOfNeZero r hr.ne')).mul_left)
      (tsupport_mul_subset_left.trans hs)
  have lim : Tendsto (fun r => ∫ z, flux v (fun y => G y * cut r y) z ∂joint K (Icc a b))
      (𝓝[>] 0) (𝓝 (∫ z, flux v G z ∂joint K (Icc a b))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun z => B * (C * ‖((1 : ℝ), v z)‖) + ‖flux v G z‖)
      (Eventually.of_forall fun r => (flux_meas h.2.1 _).aestronglyMeasurable) ?_
      ((((vel_int h).const_mul C).const_mul B).add hi.norm) ?_
    · filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
        (gt_mem_nhds (show (0 : ℝ) < 1 from one_pos))] with r hr hr'
      refine ae_of_all _ fun z => ?_
      have hcut : ‖flux v (cut r) z‖ ≤ C * ‖((1 : ℝ), v z)‖ := by
        unfold flux cut
        rw [fderiv_comp z (hc.differentiable (by simp) _) (show DifferentiableAt ℝ (fun y : ℝ × E n => r • y) z by fun_prop), fderiv_fun_const_smul (f := fun y : ℝ × E n => y) differentiableAt_id r]
        simp only [ContinuousLinearMap.comp_apply, smul_apply,
          fderiv_fun_id, ContinuousLinearMap.id_apply, map_smul, norm_smul]
        apply le_trans (mul_le_of_le_one_left (norm_nonneg _) (show ‖r‖ ≤ 1 by
          rw [Real.norm_of_nonneg (show 0 ≤ r from le_of_lt hr)]
          exact le_of_lt hr'))
        exact ((fderiv ℝ χ _).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _))
      unfold flux
      rw [fderiv_fun_mul (hg.differentiable (by simp) z) ((hd r).differentiable (by simp) z)]
      simp only [add_apply, smul_apply]
      apply (norm_add_le _ _).trans
      rw [norm_smul, norm_smul]
      exact add_le_add (mul_le_mul (hb _) hcut (norm_nonneg _) ((norm_nonneg _).trans (hb z)))
        (mul_le_of_le_one_left (norm_nonneg _) (by
          change ‖χ (r • z)‖ ≤ 1
          rw [Real.norm_of_nonneg χ.nonneg]
          exact χ.le_one))
    · refine ae_of_all _ fun z => ?_
      have he : Tendsto (fun r : ℝ => r • z) (𝓝[>] 0) (𝓝 0) := by
        simpa using (show Tendsto (fun r : ℝ => r • z) (𝓝[>] 0) (𝓝 ((0 : ℝ) • z)) from (show Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) from tendsto_id.mono_right nhdsWithin_le_nhds).smul_const z)
      apply tendsto_const_nhds.congr'
      filter_upwards [he.eventually (ball_mem_nhds _ χ.rIn_pos)] with r hm
      have eq : (fun y => G y * cut r y) =ᶠ[𝓝 z] G := by
        filter_upwards [(show ContinuousAt (fun y : ℝ × E n => r • y) z by fun_prop).eventually (χ.eventuallyEq_one_of_mem_ball (x := r • z) hm)] with y hy
        change χ (r • y) = 1 at hy
        simp [cut, hy]
      exact congrArg (fun L : (ℝ × E n) →L[ℝ] ℝ => L (1,v z)) eq.fderiv_eq.symm
  exact tendsto_nhds_unique lim (tendsto_const_nhds.congr'
    (eventually_mem_nhdsWithin.mono fun r hr => (hz r hr).2.symm))





variable {F : ℝ × E n → ℝ} {C : ℝ}

private lemma slice_cont (hc : ContinuousOn F (Icc s t ×ˢ univ)) {r : ℝ} (hr : r ∈ Icc s t) :
    Continuous (fun x => F (r,x)) :=
  hc.comp_continuous (continuous_const.prodMk continuous_id) (fun _ => ⟨hr, mem_univ _⟩)

private lemma trace_cont [IsMarkovKernel K] (h : Represents μ K)
    (hs : a < s) (hst : s < t) (ht : t < b)
    (hc : ContinuousOn F (Icc s t ×ˢ univ)) (hd : ContDiffOn ℝ ∞ F (Ioo s t ×ˢ univ))
    (hb : ∀ z ∈ Icc s t ×ˢ (univ : Set (E n)), ‖F z‖ ≤ C)
    (hD : ∀ z ∈ Ioo s t ×ˢ (univ : Set (E n)), ‖fderiv ℝ F z‖ ≤ C) :
    ContinuousOn (fun r => ∫ x, F (r,x) ∂K r) (Icc s t) := by
  have hC := (norm_nonneg _).trans (hb (s,0) ⟨left_mem_Icc.mpr hst.le, mem_univ _⟩)
  have hl : LipschitzOnWith ⟨C,hC⟩ F (Ioo s t ×ˢ univ) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [dist_eq_norm, dist_eq_norm]
    exact ((convex_Ioo s t).prod convex_univ).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (hd.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds hz)).differentiableAt
        (by simp)) hD hy hx
  have he : closure (Ioo s t ×ˢ (univ : Set (E n))) = Icc s t ×ˢ univ := by
    rw [closure_prod_eq, closure_univ, closure_Ioo hst.ne]
  have hl' := hl.closure (he.symm ▸ hc)
  rw [he] at hl'
  intro u hu
  let f := BoundedContinuousFunction.mkOfBound ⟨fun x => F (u,x), slice_cont hc hu⟩ (C+C)
    (fun x y => (dist_le_norm_add_norm _ _).trans
      (add_le_add (hb _ ⟨hu,mem_univ x⟩) (hb _ ⟨hu,mem_univ y⟩)))
  have hf : ContinuousOn (fun r => ∫ x, F (u,x) ∂K r) (Icc s t) := by
    apply ContinuousOn.mono (s := Icc a b) _ (Icc_subset_Icc hs.le ht.le)
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : (Icc a b).domRestrict (fun r => ∫ x, F (u,x) ∂K r) =
        fun r => ∫ x, f x ∂((μ r).law : Measure (E n)) := by
      funext r
      simp only [domRestrict_apply, h.2.2 r]
      rfl
    rw [heq]
    exact ProbabilityMeasure.continuous_iff_forall_continuous_integral.mp h.1 f
  have hi (r w : ℝ) (hw : w ∈ Icc s t) : Integrable (fun x => F (w,x)) (K r) :=
    (integrable_const C).mono' (slice_cont hc hw).aestronglyMeasurable
      (ae_of_all _ fun x => hb _ ⟨hw,mem_univ x⟩)
  have hlim : Tendsto (fun r => (∫ x, F (r,x) ∂K r) - ∫ x, F (u,x) ∂K r)
      (𝓝[Icc s t] u) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (show Tendsto (fun r => C * dist r u) (𝓝[Icc s t] u) (𝓝 0) by
        simpa using ((show Tendsto (fun r : ℝ => C * dist r u) (𝓝 u) (𝓝 (C * dist u u)) from (by fun_prop : Continuous (fun r : ℝ => C * dist r u)).continuousAt).mono_left (nhdsWithin_le_nhds (s := Icc s t))))
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [← integral_sub (hi r r hr) (hi r u hu)]
    have bd : ∀ x, ‖F (r,x) - F (u,x)‖ ≤ C * dist r u := by
      intro x
      simpa [← dist_eq_norm, Prod.dist_eq] using!
        hl'.dist_le_mul (x := (r,x)) (y := (u,x)) ⟨hr,mem_univ _⟩ ⟨hu,mem_univ _⟩
    simpa using norm_integral_le_of_norm_le_const (μ := K r)
      (f := fun x => F (r,x) - F (u,x)) (ae_of_all _ bd)
  simpa only [sub_add_cancel, zero_add] using! hlim.add (hf u hu)



private lemma weak_time [IsMarkovKernel K] (h : AdmissibleVelocity μ K v)
    (hs : a < s) (hst : s < t) (ht : t < b)
    (hc : ContinuousOn F (Icc s t ×ˢ univ)) (hd : ContDiffOn ℝ ∞ F (Ioo s t ×ˢ univ))
    (hb : ∀ z ∈ Icc s t ×ˢ (univ : Set (E n)), ‖F z‖ ≤ C)
    (hi : Integrable (flux v F) (joint K (Ioo s t)))
    (θ : ℝ → ℝ) (hθ : ContDiff ℝ ∞ θ) (hts : tsupport θ ⊆ Ioo s t)
    (hbθ : ∀ r, ‖θ r‖ ≤ 1) :
    (∫ z, θ z.1 * flux v F z ∂joint K (Ioo s t)) +
      (∫ r in Ioo s t, deriv θ r * ∫ x, F (r,x) ∂K r) = 0 := by
  let G := fun z : ℝ × E n => θ z.1 * F z
  let U := Ioo s t ×ˢ (univ : Set (E n))
  have hu : MeasurableSet U := measurableSet_Ioo.prod .univ
  have sub : U ⊆ Icc s t ×ˢ univ := prod_mono Ioo_subset_Icc_self Subset.rfl
  have ts : tsupport G ⊆ U := by
    refine (closure_minimal (s := Function.support G) (t := Prod.fst ⁻¹' tsupport θ)
      (fun z hz => subset_tsupport θ (show θ z.1 ≠ 0 from fun he => hz (by simp [G, he])))
      ((isClosed_tsupport θ).preimage continuous_fst)).trans ?_
    exact fun z hz => ⟨hts hz, mem_univ _⟩
  have hg : ContDiff ℝ ∞ G := by
    apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases hz : z ∈ U
    · exact (hθ.comp contDiff_fst).contDiffAt.mul
        (hd.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds hz))
    · exact (contDiff_const (c := (0 : ℝ))).contDiffAt.congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.mp (mt (@ts z) hz))
  have bg : ∀ z, ‖G z‖ ≤ C := by
    intro z
    by_cases hz : z ∈ U
    · exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
        (hbθ z.1)).trans (hb z (sub hz)))
    · rw [image_eq_zero_of_notMem_tsupport (mt (@ts z) hz), norm_zero]
      exact (norm_nonneg _).trans (hb (s,0) ⟨left_mem_Icc.mpr hst.le, mem_univ _⟩)
  have hz : ∀ z ∉ U, flux v G z = 0 := by
    intro z hnot
    unfold flux
    rw [fderiv_of_notMem_tsupport ℝ (mt (@ts z) hnot)]
    rfl
  have aeU : ∀ᵐ z ∂joint K (Ioo s t), z ∈ U := by
    rw [strip_eq hs ht]
    exact ae_restrict_mem hu
  have iF : Integrable F (joint K (Ioo s t)) := by
    apply (integrable_const C).mono' _ (aeU.mono fun z hz => hb z (sub hz))
    rw [strip_eq hs ht]
    exact (hc.mono sub).aestronglyMeasurable hu
  have i₁ := hi.bdd_mul (hθ.continuous.comp continuous_fst).aestronglyMeasurable
    (ae_of_all _ fun z => hbθ z.1)
  obtain ⟨D,hD⟩ := (isCompact_Icc (a := s) (b := t)).exists_bound_of_continuousOn
    (hθ.continuous_deriv (by simp)).continuousOn
  have i₂ := iF.bdd_mul ((hθ.continuous_deriv (by simp)).comp continuous_fst).aestronglyMeasurable
    (aeU.mono fun z hz => hD z.1 (sub hz).1)
  have eq : flux v G =ᵐ[joint K (Ioo s t)]
      (fun z => θ z.1 * flux v F z) + (fun z => deriv θ z.1 * F z) := by
    filter_upwards [aeU] with z hz
    have d := ((hθ.differentiable (by simp) z.1).hasDerivAt.comp_hasFDerivAt
      (𝕜 := ℝ) (f := Prod.fst) z (hasFDerivAt_fst (𝕜 := ℝ) (p := z)))
    have df := (hd.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds hz)).differentiableAt
      (by simp)
    change fderiv ℝ (θ ∘ Prod.fst * F) z (1,v z) = _
    rw [fderiv_mul d.differentiableAt df, d.fderiv]
    simp [flux, mul_comm]
  have ig : Integrable (flux v G) (joint K (Icc a b)) := by
    apply (integrableOn_iff_integrable_of_support_subset (s := U)
      (fun z hne => by_contra fun hnot => hne (hz z hnot))).mp
    unfold IntegrableOn
    rw [← strip_eq hs ht]
    exact (integrable_congr eq).mpr (i₁.add i₂)
  have zero := extend_test h G hg (ts.trans (prod_mono (Ioo_subset_Ioo hs.le ht.le) Subset.rfl)) bg ig
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz, ← strip_eq hs ht,
    integral_congr_ae eq] at zero
  simp only [Pi.add_apply] at zero
  simp only [Function.comp_apply] at i₁ i₂
  rw [integral_add i₁ i₂, Measure.integral_compProd i₂] at zero
  simpa only [Function.comp_apply, integral_const_mul] using zero



private def ramp (u d x : ℝ) := Real.smoothTransition ((x-u)/d)

private lemma ramp_smooth (u d : ℝ) : ContDiff ℝ ∞ (ramp u d) :=
  Real.smoothTransition.contDiff.comp (f := fun x => (x-u)/d) (by fun_prop)

private lemma ramp_zero {u d x : ℝ} (hd : 0 < d) (hx : x ≤ u) : ramp u d x = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hd.le)

private lemma ramp_one {u d x : ℝ} (hd : 0 < d) (hx : u + d ≤ x) : ramp u d x = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div hd).mpr (by linarith))

private lemma ramp_flat {u d x : ℝ} (hd : 0 < d) (hx : x ∉ Icc u (u+d)) :
    deriv (ramp u d) x = 0 := by
  rcases not_and_or.mp hx with hu | hu
  · have he : ramp u d =ᶠ[𝓝 x] fun _ => 0 :=
      (gt_mem_nhds (lt_of_not_ge hu)).mono fun y hy => ramp_zero hd (le_of_lt hy)
    rw [he.deriv_eq, deriv_const]
  · have he : ramp u d =ᶠ[𝓝 x] fun _ => 1 :=
      (lt_mem_nhds (lt_of_not_ge hu)).mono fun y hy => ramp_one hd (le_of_lt hy)
    rw [he.deriv_eq, deriv_const]

private lemma ramp_int {m : ℝ → ℝ} (hm : ContinuousOn m (Icc s t)) (u d : ℝ) :
    Integrable (fun x => deriv (ramp u d) x * m x) (volume.restrict (Ioo s t)) :=
  (((ramp_smooth u d).continuous_deriv (by simp)).continuousOn.mul hm).integrableOn_Icc.mono_set
    Ioo_subset_Icc_self

private lemma ramp_trace {m p : ℝ → ℝ} {u : ℝ} (hm : ContinuousOn m (Icc s t))
    (hst : s < t) (hu : u ∈ Icc s t) (hp : Tendsto p (𝓝[>] 0) (𝓝 u))
    (hin : ∀ᶠ d in 𝓝[>] (0 : ℝ), s ≤ p d ∧ p d + d ≤ t) :
    Tendsto (fun d => ∫ x in Ioo s t, deriv (ramp (p d) d) x * m x)
      (𝓝[>] 0) (𝓝 (m u)) := by
  have hq : Tendsto (fun d => p d + d) (𝓝[>] 0) (𝓝 u) := by
    simpa using hp.add (show Tendsto (fun d : ℝ => d) (𝓝[>] 0) (𝓝 0) from
      tendsto_id.mono_right nhdsWithin_le_nhds)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,hclose⟩ := Metric.continuousWithinAt_iff.mp (hm u hu) (ε/2) (by positivity)
  filter_upwards [self_mem_nhdsWithin, hin, Metric.tendsto_nhds.mp hp δ hδ,
    Metric.tendsto_nhds.mp hq δ hδ] with d hd hi h₁ h₂
  change 0 < d at hd
  have H := ramp_smooth (p d) d
  have hd' := H.continuous_deriv (by simp)
  have hmass : (∫ x in Ioo s t, deriv (ramp (p d) d) x) = 1 := by
    rw [restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le hst.le,
      intervalIntegral.integral_deriv_eq_sub (fun x _ => H.differentiable (by simp) x)
        (hd'.intervalIntegrable s t), ramp_zero hd hi.1, ramp_one hd hi.2, sub_zero]
  have hpos : Monotone (ramp (p d) d) := fun x y hxy =>
    Real.smoothTransition.monotone (div_le_div_of_nonneg_right (sub_le_sub_right hxy _) hd.le)
  have hi' : Integrable (deriv (ramp (p d) d)) (volume.restrict (Ioo s t)) :=
    hd'.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hnorm := norm_integral_le_of_norm_le (hi'.mul_const (ε/2))
    (f := fun x => deriv (ramp (p d) d) x * m x - deriv (ramp (p d) d) x * m u)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      by_cases hw : x ∈ Icc (p d) (p d+d)
      · have hn := hclose (Ioo_subset_Icc_self hx) (by
          rw [Real.dist_eq, abs_lt] at h₁ h₂ ⊢
          constructor <;> linarith [hw.1,hw.2])
        rw [← mul_sub, norm_mul, Real.norm_of_nonneg hpos.deriv_nonneg]
        rw [dist_eq_norm] at hn
        exact mul_le_mul_of_nonneg_left hn.le hpos.deriv_nonneg
      · simp [ramp_flat hd hw])
  rw [integral_sub (ramp_int hm _ _) (hi'.mul_const _), integral_mul_const,
    integral_mul_const, hmass, one_mul, one_mul] at hnorm
  rw [dist_eq_norm]
  exact hnorm.trans_lt (by linarith)


private def window (s t d x : ℝ) := ramp (s+d) d x - ramp (t-2*d) d x

private lemma window_bound (s t d x : ℝ) : ‖window s t d x‖ ≤ 1 := by
  unfold window ramp
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [Real.smoothTransition.nonneg ((x-(s+d))/d),
    Real.smoothTransition.nonneg ((x-(t-2*d))/d), Real.smoothTransition.le_one ((x-(s+d))/d),
    Real.smoothTransition.le_one ((x-(t-2*d))/d)]

private lemma window_support {d : ℝ} (hd : 0 < d) (h : d < (t-s)/4) :
    tsupport (window s t d) ⊆ Ioo s t := by
  refine (closure_minimal (t := Icc (s+d) (t-d)) ?_ isClosed_Icc).trans
    (Icc_subset_Ioo (by linarith) (by linarith))
  intro x hx
  change window s t d x ≠ 0 at hx
  constructor
  · by_contra! hn
    exact hx (sub_eq_zero.mpr ((ramp_zero hd hn.le).trans (ramp_zero hd (by linarith)).symm))
  · by_contra! hn
    exact hx (sub_eq_zero.mpr ((ramp_one hd (by linarith)).trans (ramp_one hd (by linarith)).symm))

private lemma window_trace {m : ℝ → ℝ} (hm : ContinuousOn m (Icc s t)) (hst : s < t) :
    Tendsto (fun d => ∫ r in Ioo s t, deriv (window s t d) r * m r)
      (𝓝[>] 0) (𝓝 (m s - m t)) := by
  have he : ∀ᶠ d in 𝓝[>] (0 : ℝ), 0 < d ∧ d < (t-s)/4 :=
    eventually_mem_nhdsWithin.and (eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (by linarith)))
  have h₁ := ramp_trace (p := fun d => s+d) hm hst (left_mem_Icc.mpr hst.le)
    (by simpa using (show ContinuousWithinAt (fun d => s+d) (Ioi 0) 0 by fun_prop).tendsto)
    (he.mono fun d hd => by constructor <;> linarith [hd.1,hd.2])
  have h₂ := ramp_trace (p := fun d => t-2*d) hm hst (right_mem_Icc.mpr hst.le)
    (by simpa using (show ContinuousWithinAt (fun d => t-2*d) (Ioi 0) 0 by fun_prop).tendsto)
    (he.mono fun d hd => by constructor <;> linarith [hd.1,hd.2])
  apply (h₁.sub h₂).congr'
  refine Eventually.of_forall fun d => ?_
  dsimp only
  rw [← integral_sub (ramp_int hm _ _) (ramp_int hm _ _)]
  apply integral_congr_ae
  refine ae_of_all _ fun r => ?_
  dsimp only
  unfold window
  rw [deriv_fun_sub ((ramp_smooth _ _).differentiable (by simp) r)
    ((ramp_smooth _ _).differentiable (by simp) r), sub_mul]

private lemma window_smooth (s t d : ℝ) : ContDiff ℝ ∞ (window s t d) :=
  (ramp_smooth _ _).sub (ramp_smooth _ _)

theorem integratedCE : Spec.integratedCE := by
  intro n a b μ K v h s t hs hst ht F hc hd bounds
  obtain ⟨C,hb,hD⟩ := bounds
  have : IsMarkovKernel K := h.1.2.1
  rcases hst.eq_or_lt with he | hst
  · subst t
    simp
  have aeU : ∀ᵐ z ∂joint K (Ioo s t), z ∈ Ioo s t ×ˢ (univ : Set (E n)) := by
    rw [strip_eq hs ht]
    exact ae_restrict_mem (measurableSet_Ioo.prod .univ)
  have hv : Integrable (fun z => ‖((1 : ℝ), v z)‖) (joint K (Ioo s t)) := by
    rw [strip_eq hs ht]
    exact (vel_int h).restrict
  have hi : Integrable (flux v F) (joint K (Ioo s t)) :=
    (hv.const_mul C).mono' (flux_meas h.2.1 F).aestronglyMeasurable
      (aeU.mono fun z hz => ((fderiv ℝ F z).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hD z hz) (norm_nonneg _)))
  refine ⟨hi, ?_⟩
  have hlim : Tendsto (fun d => ∫ z, window s t d z.1 * flux v F z ∂joint K (Ioo s t))
      (𝓝[>] 0) (𝓝 (∫ z, flux v F z ∂joint K (Ioo s t))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun z => ‖flux v F z‖)
      (Eventually.of_forall fun d =>
        (((window_smooth s t d).continuous.comp continuous_fst).measurable.mul
          (flux_meas h.2.1 F)).aestronglyMeasurable)
      (Eventually.of_forall fun d => ae_of_all _ fun z => (norm_mul_le _ _).trans
        (mul_le_of_le_one_left (norm_nonneg _) (window_bound _ _ _ _))) hi.norm ?_
    filter_upwards [aeU] with z hz
    obtain ⟨hl,hr⟩ := hz.1
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (show 0 < (z.1-s)/2 by linarith)),
      eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (show 0 < (t-z.1)/2 by linarith))]
      with d hd h₁ h₂
    change 0 < d at hd
    rw [window, ramp_one hd (by linarith), ramp_zero hd (by linarith), sub_zero, one_mul]
  have hm := trace_cont h.1 hs hst ht hc hd hb hD
  have hz := tendsto_nhds_unique (hlim.add (window_trace hm hst))
    (show Tendsto _ (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) from
      tendsto_const_nhds.congr' (by
        filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
          (gt_mem_nhds (show 0 < (t-s)/4 by linarith))] with d hd' hd''
        exact (weak_time h hs hst ht hc hd hb hi _ (window_smooth s t d)
          (window_support hd' hd'') (window_bound s t d)).symm))
  change _ = ∫ z, flux v F z ∂joint K (Ioo s t)
  linarith

end A056.OT.Dynamic




