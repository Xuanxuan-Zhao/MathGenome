import Mathlib.Topology.ContinuousMap.BoundedCompactlySupported
import Mathlib.MeasureTheory.VectorMeasure.SetIntegral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Haar.Unique
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.SmoothConvolution
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.MollifierKernel
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.RadonData
import Mathlib.Analysis.Calculus.ContDiff.Convolution

noncomputable section
open MeasureTheory Filter Topology Metric ContinuousLinearMap
open scoped ContDiff Convolution
namespace A056.Smoothing
variable {d : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

lemma diff_smooth (vs : List (E d)) {f : E d → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (diff vs f) := by
  induction vs with
  | nil => exact hf
  | cons v vs ih =>
    exact (ih.fderiv_right (by simp)).clm_apply contDiff_const

lemma diff_reflect (vs : List (E d)) {f : E d → ℝ} (hf : ContDiff ℝ ∞ f) (x : E d) :
    diff vs (fun y => f (x-y)) = fun y => (-1 : ℝ)^vs.length * diff vs f (x-y) := by
  induction vs with
  | nil => simp [diff]
  | cons v vs ih =>
    rw [diff, ih]
    funext y
    have h := ((diff_smooth vs hf).differentiable (by simp) (x-y)).hasFDerivAt.comp y
      ((hasFDerivAt_const x y (𝕜 := ℝ)).sub (hasFDerivAt_id y))
    erw [(h.const_smul ((-1 : ℝ)^vs.length)).fderiv]
    simp [diff, pow_succ]

lemma kernel_support {t : ℝ} (ht : 0 < t) (x : E d) :
    tsupport (fun y => scaledMollifier d t (x-y)) ⊆ closedBall x t := by
  apply closure_minimal _ isClosed_closedBall
  intro y hy
  have h : x-y ∈ tsupport (scaledMollifier d t) := subset_tsupport _ hy
  rw [(scaledMollifier_properties d t ht).2.2.2.2.1, mem_closedBall, dist_zero_right] at h
  rwa [mem_closedBall, dist_comm, dist_eq_norm]

theorem commute : Spec.commute := by
  intro d V _ _ _ Ω T S vs _ hT hw t ht x hx
  have hs := (scaledMollifier_properties d t ht).1
  have hk := kernel_support ht x
  rw [(hT t ht).2 vs x hx, smooth, hw (fun y => scaledMollifier d t (x-y)) (hs.comp (contDiff_const.sub contDiff_id))
    ((isCompact_closedBall x t).of_isClosed_subset (isClosed_tsupport _) hk) (hk.trans hx),
    diff_reflect vs hs x]
  congr 1
  funext y
  rw [← mul_assoc, ← mul_pow]
  simp

theorem lipschitz : Spec.lipschitz := by
  intro d V _ _ _ u L hu t ht
  obtain ⟨hs, _, hn, _, _, hc, hi, he⟩ := scaledMollifier_properties d t ht
  have hc' := hc.convolutionExists_left (lsmul ℝ ℝ) hs.continuous
    (hu.continuous.locallyIntegrable (μ := (volume : Measure (E d))))
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [smooth, byFunction, Measure.restrict_univ, ← convolution_lsmul_swap,
    dist_eq_norm_sub, convolution_def]
  rw [← integral_sub (hc' x) (hc' y)]
  refine (norm_integral_le_integral_norm _).trans ?_
  apply le_trans (b := ∫ z, scaledMollifier d t z * (L * ‖x-y‖ : ℝ))
  · apply integral_mono ((hc' x).integrable.sub (hc' y).integrable).norm (hi.mul_const _)
    intro z
    simp only [Pi.sub_apply, lsmul_apply, ← smul_sub, norm_smul, Real.norm_of_nonneg (hn z)]
    apply mul_le_mul_of_nonneg_left _ (hn z)
    simpa [dist_eq_norm_sub] using hu.dist_le_mul (x-z) (y-z)
  · rw [integral_mul_const, he, one_mul]

lemma smooth_eq_conv (Ω : Set (E d)) (hΩ : MeasurableSet Ω) (u : E d → V) (t : ℝ) :
    smooth (byFunction Ω u) t = scaledMollifier d t ⋆[lsmul ℝ ℝ, volume] Ω.indicator u := by
  funext x
  rw [convolution_lsmul_swap, smooth, byFunction, ← integral_indicator hΩ]
  congr 1
  funext y
  by_cases h : y ∈ Ω <;> simp [h]

theorem uniform : Spec.uniform := by
  intro d V _ _ _ Ω u ho hu K hk hko
  obtain ⟨r, hr, hro⟩ := hk.exists_cthickening_subset_open ho hko
  have huc := hk.cthickening.uniformContinuousOn_of_continuous (hu.mono hro)
  rw [Metric.uniformContinuousOn_iff] at huc
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  obtain ⟨δ, hd, hδ⟩ := huc (ε/2) (half_pos hε)
  filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds (lt_min hr hd)).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi 0))] with t ht htr
  intro x hx
  obtain ⟨_, _, hn, _, hs, _, _, he⟩ := scaledMollifier_properties d t ht
  rw [dist_comm, smooth_eq_conv Ω ho.measurableSet]
  refine lt_of_le_of_lt (dist_convolution_le (half_pos hε).le
    (R := min r δ) ?_ hn he ?_ ?_) (half_lt_self hε)
  · exact (subset_tsupport _).trans (hs ▸ closedBall_subset_ball htr)
  · exact (aestronglyMeasurable_indicator_iff ho.measurableSet).mpr
      (hu.aestronglyMeasurable ho.measurableSet)
  · intro y hy
    obtain ⟨hyr, hyd⟩ := lt_min_iff.mp (mem_ball.mp hy)
    have hym := mem_cthickening_of_dist_le y x r K hx hyr.le
    rw [Set.indicator_of_mem (hro hym)]
    exact (hδ y hym x (self_subset_cthickening _ hx) hyd).le

lemma diff_support (vs : List (E d)) (f : E d → ℝ) :
    tsupport (diff vs f) ⊆ tsupport f := by
  induction vs with
  | nil => exact Set.Subset.rfl
  | cons v vs ih =>
    apply Set.Subset.trans _ ((tsupport_fderiv_subset ℝ (f := diff vs f)).trans ih)
    apply closure_minimal _ (isClosed_tsupport _)
    intro y hy
    apply subset_tsupport
    intro h
    exact hy (by simp [diff, show fderiv ℝ (diff vs f) y = 0 from h])

lemma diff_congr (vs : List (E d)) {f g : E d → V} {x : E d} (h : f =ᶠ[𝓝 x] g) :
    diff vs f =ᶠ[𝓝 x] diff vs g := by
  induction vs with
  | nil => exact h
  | cons v vs ih =>
    filter_upwards [eventually_eventually_nhds.mpr ih] with y hy
    simp only [diff, EventuallyEq.fderiv_eq (𝕜 := ℝ) hy]

lemma diff_conv [FiniteDimensional ℝ V] (vs : List (E d)) {u : E d → V}
    (hu : LocallyIntegrable u) {k : E d → ℝ} (hk : ContDiff ℝ ∞ k) (hc : HasCompactSupport k) :
    diff vs (u ⋆[(lsmul ℝ ℝ).flip, volume] k) =
      u ⋆[(lsmul ℝ ℝ).flip, volume] diff vs k := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    have hs := diff_smooth vs hk
    have hcs : HasCompactSupport (diff vs k) :=
      hc.of_isClosed_subset (isClosed_tsupport _) (diff_support vs k)
    rw [diff, ih]
    funext x
    rw [(hcs.hasFDerivAt_convolution_right _ hu (hs.of_le (by simp)) x).fderiv,
      convolution_precompR_apply _ hu (hcs.fderiv ℝ) (hs.continuous_fderiv (by simp))]
    rfl

lemma local_conv_eq {Ω K : Set (E d)} (hsub : K ⊆ Ω)
    (u : E d → V) {t : ℝ} (ht : 0 < t) {x : E d} (hx : closedBall x t ⊆ K)
    (vs : List (E d)) :
    byFunction Ω u (fun y => diff vs (scaledMollifier d t) (x-y)) =
      (K.indicator u ⋆[(lsmul ℝ ℝ).flip, volume] diff vs (scaledMollifier d t)) x := by
  rw [byFunction, convolution_def]
  have h : ∀ y ∉ K, diff vs (scaledMollifier d t) (x-y) = 0 := by
    intro y hy
    by_contra hn
    have hm := diff_support vs (scaledMollifier d t) (subset_tsupport _ hn)
    rw [(scaledMollifier_properties d t ht).2.2.2.2.1, mem_closedBall, dist_zero_right] at hm
    apply hy (hx _)
    rwa [mem_closedBall, dist_comm, dist_eq_norm]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (by
    intro y hy; simp [h y (mt (@hsub y) hy)])]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by
    by_cases hy : y ∈ K
    · simp [hy]
    · simp [h y hy]

lemma local_ball {Ω : Set (E d)} (ho : IsOpen Ω) {x : E d} {t : ℝ}
    (hx : x ∈ inside Ω t) :
    ∃ K : Set (E d), IsCompact K ∧ K ⊆ Ω ∧ ∀ᶠ z in 𝓝 x, closedBall z t ⊆ K := by
  obtain ⟨r, hr, hs⟩ := (isCompact_closedBall x t).exists_cthickening_subset_open ho hx
  refine ⟨_, (isCompact_closedBall x t).cthickening, hs, ?_⟩
  filter_upwards [ball_mem_nhds x hr] with z hz
  intro y hy
  apply mem_cthickening_of_dist_le y (y-z+x)
  · simpa [mem_closedBall, dist_eq_norm_sub] using hy
  · simpa [mem_ball, dist_eq_norm_sub, sub_add_eq_sub_sub] using
      (mem_ball.mp hz).le

theorem functionSmooth : Spec.functionSmooth := by
  intro d V _ _ _ Ω u ho hu
  constructor
  · intro t ht
    obtain ⟨hs, _, _, _, _, hc, _, _⟩ := scaledMollifier_properties d t ht
    have aux : ∀ x ∈ inside Ω t, ContDiffAt ℝ ∞ (smooth (byFunction Ω u) t) x ∧
        ∀ vs, diff vs (smooth (byFunction Ω u) t) x =
          byFunction Ω u (fun y => diff vs (scaledMollifier d t) (x-y)) := by
      intro x hx
      obtain ⟨K,hK,hKo,hb⟩ := local_ball ho hx
      have hi : Integrable (K.indicator u) := ((hu.mono_set hKo).integrableOn_isCompact hK).integrable_indicator hK.measurableSet
      have he : smooth (byFunction Ω u) t =ᶠ[𝓝 x]
          K.indicator u ⋆[(lsmul ℝ ℝ).flip, volume] scaledMollifier d t :=
        hb.mono fun _ hz => local_conv_eq hKo u ht hz []
      refine ⟨(hc.contDiff_convolution_right _ hi.locallyIntegrable hs).contDiffAt.congr_of_eventuallyEq he, ?_⟩
      intro vs
      rw [(diff_congr vs he).eq_of_nhds, diff_conv vs hi.locallyIntegrable hs hc,
        local_conv_eq hKo u ht hb.self_of_nhds vs]
    exact ⟨fun x hx => (aux x hx).1.contDiffWithinAt, fun vs x hx => (aux x hx).2 vs⟩
  · intro t ht x _
    unfold smooth byFunction
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    simp only [norm_smul, Real.norm_of_nonneg ((scaledMollifier_properties d t ht).2.2.1 _),
      smul_eq_mul]

open scoped ENNReal
lemma lp_power {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p < ⊤)
    {μ : Measure (E d)} {u : E d → V} (hu : AEStronglyMeasurable u μ) :
    eLpNorm u p μ ^ p.toReal = ∫⁻ x, ‖u x‖ₑ ^ p.toReal ∂μ := by
  have hp0 := lt_of_lt_of_le zero_lt_one hp
  have h := ENNReal.toReal_pos hp0.ne' hpt.ne
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0.ne' hpt.ne hu,
    ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ h.ne', ENNReal.rpow_one]

lemma avg_bound {p C : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p < ⊤)
    (μ : Measure (E d)) [IsProbabilityMeasure μ] (F : E d → E d → V)
    (hm : AEStronglyMeasurable (Function.uncurry F) (volume.prod μ))
    (hb : ∀ᵐ y ∂μ, eLpNorm (fun x => F x y) p volume ≤ C) :
    eLpNorm (fun x => ∫ y, F x y ∂μ) p volume ≤ C := by
  have h := ENNReal.toReal_pos (ne_of_gt (lt_of_lt_of_le zero_lt_one hp)) hpt.ne
  apply (ENNReal.rpow_le_rpow_iff h).mp
  erw [lp_power hp hpt hm.integral_prod_right']
  calc
    _ ≤ ∫⁻ x, ∫⁻ y, ‖F x y‖ₑ ^ p.toReal ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hm.prodMk_left] with x hx
      rw [← lp_power hp hpt (show AEStronglyMeasurable (F x) μ from hx)]
      exact ENNReal.rpow_le_rpow ((enorm_integral_le_lintegral_enorm _).trans
        (lintegral_enorm_le_eLpNorm_one.trans (eLpNorm_le_eLpNorm_of_exponent_le hp))) h.le
    _ = ∫⁻ y, ∫⁻ x, ‖F x y‖ₑ ^ p.toReal ∂volume ∂μ :=
      lintegral_lintegral_swap (hm.enorm.pow_const _)
    _ ≤ ∫⁻ _y, C ^ p.toReal ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hb, hm.prodMk_right] with y hy hym
      rw [← lp_power hp hpt (show AEStronglyMeasurable (fun x => F x y) volume from hym)]
      exact ENNReal.rpow_le_rpow hy h.le
    _ = _ := by simp

lemma translation {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p < ⊤)
    {u : E d → V} (hu : MemLp u p) :
    Tendsto (fun y => eLpNorm ((fun x => u (x-y)) - u) p volume) (𝓝 0) (𝓝 0) := by
  let : Fact (1 ≤ p) := ⟨hp⟩
  let g : E d → C(E d, E d) := fun y => ⟨fun x => x-y, continuous_id.sub continuous_const⟩
  have hg : Continuous g := ContinuousMap.continuous_of_continuous_uncurry g
    (continuous_snd.sub continuous_fst)
  have hm : ∀ y, MeasurePreserving (g y) volume volume := measurePreserving_sub_right volume
  have hc := (continuous_const (y := hu.toLp u)).compMeasurePreservingLp hg hm hpt.ne
  have he (y) : ⇑(Lp.compMeasurePreserving (g y) (hm y) (hu.toLp u)) =ᵐ[volume]
      fun x => u (x-y) :=
    (Lp.coeFn_compMeasurePreserving _ _).trans ((hm y).quasiMeasurePreserving.ae_eq hu.coeFn_toLp)
  have hz : Lp.compMeasurePreserving (g 0) (hm 0) (hu.toLp u) = hu.toLp u :=
    Lp.ext ((he 0).trans (by simpa using hu.coeFn_toLp.symm))
  have ht := hc.tendsto 0
  rw [hz, Lp.tendsto_Lp_iff_tendsto_eLpNorm] at ht
  exact ht.congr' (Eventually.of_forall fun y => eLpNorm_congr_ae ((he y).sub EventuallyEq.rfl))

def kernelLaw (d : ℕ) (t : ℝ) : Measure (E d) :=
  volume.withDensity (fun y => ENNReal.ofReal (scaledMollifier d t y))

lemma kernelProb (d : ℕ) {t : ℝ} (ht : 0 < t) : IsProbabilityMeasure (kernelLaw d t) := by
  obtain ⟨_, _, hn, _, _, _, hi, he⟩ := scaledMollifier_properties d t ht
  constructor
  rw [kernelLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hn), he, ENNReal.ofReal_one]

lemma average_eq {t : ℝ} (ht : 0 < t) (u : E d → V) :
    (∫ y, u y ∂kernelLaw d t) = ∫ y, scaledMollifier d t y • u y := by
  obtain ⟨hs, _, hn, _⟩ := scaledMollifier_properties d t ht
  rw [kernelLaw, integral_withDensity_eq_integral_toReal_smul
    hs.continuous.measurable.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hn _)]

theorem globalLp : Spec.globalLp := by
  intro d V _ _ _ u p hp hpt hu
  have hm := hu.aestronglyMeasurable
  have hloc := hu.locallyIntegrable hp
  have he (t : ℝ) : smooth (byFunction Set.univ u) t =
      scaledMollifier d t ⋆[lsmul ℝ ℝ, volume] u := by
    rw [smooth_eq_conv _ MeasurableSet.univ, Set.indicator_univ]
  constructor
  · intro t ht
    have := kernelProb d ht
    rw [he]
    obtain ⟨hs, _, _, _, _, hc, _⟩ := scaledMollifier_properties d t ht
    have hb := avg_bound hp hpt (C := eLpNorm u p volume) (kernelLaw d t)
      (fun x y => u (x-y)) (hm.comp_quasiMeasurePreserving
        (quasiMeasurePreserving_sub_of_right_invariant _ _))
      (Eventually.of_forall fun y => (eLpNorm_comp_measurePreserving hm
        (measurePreserving_sub_right volume y)).le)
    simp_rw [average_eq ht _] at hb
    exact hb.trans_lt hu
  · apply ENNReal.tendsto_nhds_zero.mpr
    intro ε hε
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp
      (ENNReal.tendsto_nhds_zero.mp (translation hp hpt hu) ε hε)
    filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds hr).filter_mono
      (nhdsWithin_le_nhds (s := Set.Ioi 0))] with t ht htr
    have := kernelProb d ht
    obtain ⟨hs, _, _, _, hsupp, hc, hi, hone⟩ := scaledMollifier_properties d t ht
    have hdiff : smooth (byFunction Set.univ u) t - u =
        fun x => ∫ y, u (x-y) - u x ∂kernelLaw d t := by
      funext x
      rw [Pi.sub_apply, he, average_eq ht _]
      simp_rw [smul_sub]
      erw [integral_sub (hc.convolutionExists_left (lsmul ℝ ℝ) hs.continuous hloc x)
        (hi.smul_const (u x)), integral_smul_const, hone, one_smul]
      rfl
    rw [hdiff]
    apply avg_bound hp hpt (kernelLaw d t) (fun x y => u (x-y) - u x)
    · exact (hm.comp_quasiMeasurePreserving
        (quasiMeasurePreserving_sub_of_right_invariant _ _)).sub
          (hm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)
    · apply (ae_withDensity_iff hs.continuous.measurable.ennreal_ofReal).mpr
      exact Eventually.of_forall fun y hy => hsub ((closedBall_subset_ball htr)
        (hsupp ▸ subset_tsupport _ (show y ∈ Function.support (scaledMollifier d t) from
          fun h => hy (by simp [h]))))

theorem localLp : Spec.localLp := by
  intro d V _ _ _ Ω u p ho hp hpt hu K hk hko
  obtain ⟨r, hr, hro⟩ := hk.exists_cthickening_subset_open ho hko
  let B := cthickening r K
  have hB : MeasurableSet B := hk.cthickening.measurableSet
  have hi := (memLp_indicator_iff_restrict hB.nullMeasurableSet).mpr
    (hu B hk.cthickening hro)
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds hr).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi 0)),
    ENNReal.tendsto_nhds_zero.mp (globalLp _ p hp hpt hi).2 ε hε] with t ht htr hb
  refine le_trans ?_ hb
  apply le_trans _ (eLpNorm_mono_measure _ (Measure.restrict_le_self (s := K)))
  apply le_of_eq
  apply eLpNorm_congr_ae
  filter_upwards [ae_restrict_mem hk.measurableSet] with x hx
  have hball : closedBall x t ⊆ B :=
    (closedBall_subset_closedBall htr.le).trans (closedBall_subset_cthickening hx r)
  rw [Pi.sub_apply, Pi.sub_apply, Set.indicator_of_mem (self_subset_cthickening _ hx)]
  exact congrArg (· - u x) ((local_conv_eq hro u ht hball []).trans
    (by simp only [smooth, byFunction, Measure.restrict_univ, convolution_def, diff]; rfl))
open BoundedContinuousFunction

def shift {f : E d → V} (hf : Continuous f) (hc : HasCompactSupport f)
    (x : E d) : E d →ᵇ V :=
  ofNormedAddCommGroup (fun y => f (x-y)) (hf.comp (continuous_const.sub continuous_id))
    (hc.exists_bound_of_continuous hf).choose
    (fun _ => (hc.exists_bound_of_continuous hf).choose_spec _)

def switchArgs : (E d →ᵇ (E d →L[ℝ] V)) →L[ℝ] E d →L[ℝ] (E d →ᵇ V) := by
  let L :=
    (show (E d →ᵇ (E d →L[ℝ] V)) →ₗ[ℝ] E d →ₗ[ℝ] (E d →ᵇ V) from
      { toFun := fun g =>
          { toFun := fun v => (ContinuousLinearMap.apply ℝ V v).compLeftContinuousBounded _ g
            map_add' := by intro a b; ext y; exact map_add (g y) _ _
            map_smul' := by intro c a; ext y; exact map_smul (g y) _ _ }
        map_add' := by intro g h; ext v y; rfl
        map_smul' := by intro c g; ext v y; rfl })
  refine LinearMap.mkContinuous₂ (𝕜 := ℝ) (𝕜₂ := ℝ) (𝕜₃ := ℝ) (E := E d →ᵇ (E d →L[ℝ] V)) (F := E d) (G := E d →ᵇ V) (σ₁₃ := RingHom.id ℝ) (σ₂₃ := RingHom.id ℝ) L 1 ?_
  intro g v
  rw [one_mul]
  apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
  intro y
  exact ((g y).le_opNorm v).trans (mul_le_mul_of_nonneg_right (g.norm_coe_le_norm y)
    (norm_nonneg _))

lemma shift_deriv {f : E d → V} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (x : E d) : HasFDerivAt (shift hf.continuous hc)
      (switchArgs (shift (hf.continuous_fderiv (by simp)) (hc.fderiv ℝ) x)) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨r, hr, h⟩ := Metric.uniformContinuous_iff.mp
    ((hc.fderiv ℝ).uniformContinuous_of_continuous (hf.continuous_fderiv (by simp))) ε hε
  filter_upwards [ball_mem_nhds (0 : E d) hr] with v hv
  apply (BoundedContinuousFunction.norm_le (mul_nonneg hε.le (norm_nonneg v))).mpr
  intro y
  change ‖f (x+v-y) - f (x-y) - fderiv ℝ f (x-y) v‖ ≤ ε * ‖v‖
  have hv' : x+v-y ∈ ball (x-y) r := by
    simpa [mem_ball, dist_eq_norm_sub] using hv
  have h' := (convex_ball (x-y) r).norm_image_sub_le_of_norm_fderiv_le'
    (f := f) (φ := fderiv ℝ f (x-y)) (C := ε)
    (fun z _ => hf.differentiable (by simp) z)
    (fun z hz => by rw [← dist_eq_norm_sub]; exact (h (mem_ball.mp hz)).le)
    (mem_ball_self hr) hv'
  simpa using h'

lemma shift_contDiff {f : E d → V} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ContDiff ℝ ∞ (shift hf.continuous hc) := by
  apply contDiff_infty.mpr
  intro n
  induction n generalizing V with
  | zero => simpa using (show Differentiable ℝ (shift hf.continuous hc) from
      fun x => (shift_deriv hf hc x).differentiableAt).continuous
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun x => (shift_deriv hf hc x).differentiableAt, by simp, ?_⟩
    rw [show fderiv ℝ (shift hf.continuous hc) = _ from funext fun x => (shift_deriv hf hc x).fderiv]
    exact switchArgs.contDiff.comp (ih (hf.fderiv_right (by simp)) (hc.fderiv ℝ))

lemma diff_shift (L : (E d →ᵇ ℝ) →L[ℝ] V) (vs : List (E d)) {f : E d → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    diff vs (L ∘ shift hf.continuous hc) = L ∘ shift (diff_smooth vs hf).continuous
      (hc.of_isClosed_subset (isClosed_tsupport _) (diff_support vs f)) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    rw [diff, ih]
    funext x
    rw [(L.hasFDerivAt.comp x (shift_deriv (diff_smooth vs hf) (hc.of_isClosed_subset (isClosed_tsupport _) (diff_support vs f)) x)).fderiv]
    rfl

def localAction (Ω : Set (E d)) (T : (E d → ℝ) → V) : Prop :=
  ∀ K, IsCompact K → K ⊆ Ω → ∃ L : (E d →ᵇ ℝ) →L[ℝ] V,
    ∀ f : E d →ᵇ ℝ, tsupport f ⊆ K → T f = L f

lemma regular_of_action {Ω : Set (E d)} {T : (E d → ℝ) → V}
    (ho : IsOpen Ω) (ha : localAction Ω T) : regularizes Ω T := by
  intro t ht
  obtain ⟨hs, _, _, _, _, hc, _⟩ := scaledMollifier_properties d t ht
  have aux : ∀ x ∈ inside Ω t, ContDiffAt ℝ ∞ (smooth T t) x ∧
      ∀ vs, diff vs (smooth T t) x = T (fun y => diff vs (scaledMollifier d t) (x-y)) := by
    intro x hx
    obtain ⟨K,hK,hKo,hb⟩ := local_ball ho hx
    obtain ⟨L,hL⟩ := ha K hK hKo
    have he : smooth T t =ᶠ[𝓝 x] L ∘ shift hs.continuous hc :=
      hb.mono fun z hz => hL (shift hs.continuous hc z) ((kernel_support ht z).trans hz)
    refine ⟨(L.contDiff.comp (shift_contDiff hs hc)).contDiffAt.congr_of_eventuallyEq he, ?_⟩
    intro vs
    rw [(diff_congr vs he).eq_of_nhds, diff_shift L vs hs hc, Function.comp_apply]
    symm
    refine hL (shift (diff_smooth vs hs).continuous (hc.of_isClosed_subset (isClosed_tsupport _) (diff_support vs _)) x) ?_
    apply Set.Subset.trans _ hb.self_of_nhds
    apply closure_minimal _ isClosed_closedBall
    intro y hy
    have hm := diff_support vs (scaledMollifier d t) (subset_tsupport _ (show
      x-y ∈ Function.support (diff vs (scaledMollifier d t)) from hy))
    rw [(scaledMollifier_properties d t ht).2.2.2.2.1, mem_closedBall, dist_zero_right] at hm
    rwa [mem_closedBall, dist_comm, dist_eq_norm]
  exact ⟨fun x hx => (aux x hx).1.contDiffWithinAt, fun vs x hx => (aux x hx).2 vs⟩

lemma vague_of_action [FiniteDimensional ℝ V] {Ω : Set (E d)} {T : (E d → ℝ) → V}
    (ho : IsOpen Ω) (ha : localAction Ω T) : vague Ω T := by
  intro φ hf hc hsub
  obtain ⟨r, hr, hro⟩ := hc.exists_cthickening_subset_open ho hsub
  obtain ⟨L,hL⟩ := ha _ hc.cthickening hro
  let f := ofCompactSupport φ hf hc
  change Tendsto _ _ (𝓝 (T f))
  rw [hL f (self_subset_cthickening _)]
  let F (t : ℝ) (x : E d) : E d →ᵇ ℝ := if h : 0 < t then
      φ x • shift (scaledMollifier_properties d t h).1.continuous
        (scaledMollifier_properties d t h).2.2.2.2.2.1 x else 0
  have hi (t : ℝ) (ht : 0 < t) : Integrable (F t) := by
    simp only [F, dite_eq_left ht]
    exact (hf.smul (shift_contDiff (scaledMollifier_properties d t ht).1 _).continuous).integrable_of_hasCompactSupport
      (hc.smul_right)
  have htend : Tendsto (fun t => ∫ x, F t x) (𝓝[>] 0) (𝓝 f) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨δ, hd, hδ⟩ := Metric.uniformContinuous_iff.mp
      (hc.uniformContinuous_of_continuous hf) (ε/2) (half_pos hε)
    filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds hd).filter_mono
      (nhdsWithin_le_nhds (s := Set.Ioi 0))] with t ht htd
    obtain ⟨_, he, hn, _, hs, _, _, hone⟩ := scaledMollifier_properties d t ht
    rw [dist_eq_norm_sub]
    apply lt_of_le_of_lt _ (half_lt_self hε)
    apply (BoundedContinuousFunction.norm_le (half_pos hε).le).mpr
    intro y
    have hy : (∫ x, F t x) y = (scaledMollifier d t ⋆[lsmul ℝ ℝ, volume] φ) y := by
      change evalCLM ℝ y (∫ x, F t x) = _
      rw [← (evalCLM ℝ y).integral_comp_comm (hi t ht), convolution_lsmul_swap]
      apply integral_congr_ae
      refine Eventually.of_forall fun x => ?_
      simp only [F, dite_eq_left (show 0 < t from ht)]
      change φ x * scaledMollifier d t (x-y) = scaledMollifier d t (y-x) * φ x
      rw [← neg_sub x y, he, mul_comm]
    rw [BoundedContinuousFunction.sub_apply, hy, ← dist_eq_norm_sub]
    exact dist_convolution_le (half_pos hε).le (R := δ)
      ((subset_tsupport _).trans (hs ▸ closedBall_subset_ball htd)) hn hone hf.aestronglyMeasurable
      (fun x hx => (hδ (mem_ball.mp hx)).le)
  apply (L.continuous.continuousAt.tendsto.comp htend).congr'
  filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds hr).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi 0))] with t ht htr
  change L (∫ x, F t x) = _
  rw [← L.integral_comp_comm (hi t ht), byFunction,
    setIntegral_eq_integral_of_forall_compl_eq_zero (by
      intro x hx; rw [image_eq_zero_of_notMem_tsupport (mt (@hsub x) hx), zero_smul])]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  simp only [F, dite_eq_left (show 0 < t from ht), map_smul]
  by_cases hx : x ∈ tsupport φ
  · congr 1
    exact (hL (shift (scaledMollifier_properties d t ht).1.continuous
      (scaledMollifier_properties d t ht).2.2.2.2.2.1 x) ((kernel_support ht x).trans
      ((closedBall_subset_closedBall htr.le).trans (closedBall_subset_cthickening hx r)))).symm
  · simp [image_eq_zero_of_notMem_tsupport hx]

variable {Ω : Set (E d)}

lemma compact_lift {K : Set (E d)} (hk : IsCompact K) (h : K ⊆ Ω) :
    IsCompact ((Subtype.val : Ω → E d) ⁻¹' K) :=
  IsInducing.subtypeVal.isCompact_preimage' hk (by rwa [Subtype.range_val])

lemma int_bounded (ν : Measure Ω) [IsFiniteMeasure ν] (f : E d →ᵇ ℝ) :
    Integrable (fun y : Ω => f y.val) ν :=
  Integrable.of_bound (f.continuous.comp continuous_subtype_val).aestronglyMeasurable ‖f‖
    (Eventually.of_forall fun y => f.norm_coe_le_norm y.val)

def finiteAction (ν : Measure Ω) [IsFiniteMeasure ν] : (E d →ᵇ ℝ) →L[ℝ] ℝ := by
  let A : (E d →ᵇ ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f => ∫ y, f y.val ∂ν
      map_add' := fun f g => integral_add (int_bounded ν f) (int_bounded ν g)
      map_smul' := fun c f => integral_smul c (fun y : Ω => f y.val) }
  refine A.mkContinuous (ν.real Set.univ) fun f => ?_
  rw [mul_comm]
  exact norm_integral_le_of_norm_le_const (f := fun y : Ω => f y.val)
    (Eventually.of_forall fun y => f.norm_coe_le_norm y.val)

theorem measureSmooth : Spec.measureSmooth := by
  intro d Ω μ ho hμ
  have ha : localAction Ω (byMeasure μ) := by
    intro K hk hs
    let B := (Subtype.val : Ω → E d) ⁻¹' K
    have : IsFiniteMeasure (μ.restrict B) := ⟨by
      rw [Measure.restrict_apply_univ]; exact (compact_lift hk hs).measure_lt_top⟩
    refine ⟨finiteAction (μ.restrict B), fun f hf => ?_⟩
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero (s := B)
      (f := fun y : Ω => f y.val) (fun y hy => image_eq_zero_of_notMem_tsupport
        (mt (@hf y.val) hy))).symm
  refine ⟨regular_of_action ho ha, vague_of_action ho ha, ?_⟩
  intro t ht x _
  exact integral_nonneg fun y => (scaledMollifier_properties d t ht).2.2.1 _

variable [FiniteDimensional ℝ V]

def vectorAction (ν : VectorMeasure Ω V) [IsFiniteMeasure ν.variation] :
    (E d →ᵇ ℝ) →L[ℝ] V := by
  let A : (E d →ᵇ ℝ) →ₗ[ℝ] V :=
    { toFun := fun f => ∫ᵛ y, f y.val ∂[lsmul ℝ ℝ; ν]
      map_add' := fun f g => VectorMeasure.integral_add
        (int_bounded ν.variation f) (int_bounded ν.variation g)
      map_smul' := fun c f => VectorMeasure.integral_fun_smul ν _ c (fun y => f y.val) }
  refine A.mkContinuous (‖lsmul ℝ ℝ (E := V)‖ * ν.variation.real Set.univ) fun f => ?_
  rw [mul_comm _ ‖f‖, ← mul_assoc]
  exact VectorMeasure.norm_integral_le_of_norm_le_const (f := fun y : Ω => f y.val)
    (Eventually.of_forall fun y => f.norm_coe_le_norm y.val)

lemma vector_eq (μ : LocalVectorMeasure Ω V) (φ : E d → ℝ) (U : RCOpen Ω)
    (h : tsupport (fun y : Ω => φ y.val) ⊆ U.val) :
    byVector μ φ = ∫ᵛ y, φ y.val ∂[lsmul ℝ ℝ; μ.val U] := by
  have hex : ∃ W : RCOpen Ω, tsupport (fun y : Ω => φ y.val) ⊆ W.val := ⟨U,h⟩
  rw [byVector, dite_eq_left hex]
  let Z : RCOpen Ω := ⟨hex.choose.val ∪ U.val, hex.choose.property.1.union U.property.1, by
    rw [closure_union]; exact hex.choose.property.2.union U.property.2⟩
  have aux (W : RCOpen Ω) (hs : W.val ⊆ Z.val)
      (hw : tsupport (fun y : Ω => φ y.val) ⊆ W.val) :
      (∫ᵛ y, φ y.val ∂[lsmul ℝ ℝ; μ.val W]) = ∫ᵛ y, φ y.val ∂[lsmul ℝ ℝ; μ.val Z] := by
    rw [← μ.property.2 W Z hs]
    exact VectorMeasure.setIntegral_eq_integral_of_forall_compl_eq_zero
      W.property.1.measurableSet (fun y hy => image_eq_zero_of_notMem_tsupport (f := fun y : Ω => φ y.val) (mt (@hw y) hy))
  exact (aux _ Set.subset_union_left hex.choose_spec).trans (aux U Set.subset_union_right h).symm

lemma enclose (ho : IsOpen Ω) {K : Set (E d)} (hk : IsCompact K) (hs : K ⊆ Ω) :
    ∃ U : RCOpen Ω, ∀ φ : E d → ℝ, tsupport φ ⊆ K →
      tsupport (fun y : Ω => φ y.val) ⊆ U.val := by
  have := ho.locallyCompactSpace
  obtain ⟨U,hu,hsu,_,hcu⟩ := exists_open_between_and_isCompact_closure
    (compact_lift hk hs) isOpen_univ (Set.subset_univ _)
  refine ⟨⟨U, hu, hcu⟩, fun φ hφ => Set.Subset.trans ?_ hsu⟩
  exact closure_minimal (fun y hy => hφ (subset_tsupport _ hy))
    (compact_lift hk hs).isClosed

theorem vectorSmooth : Spec.vectorSmooth := by
  intro d V _ _ _ Ω μ ho
  have ha : localAction Ω (byVector μ) := by
    intro K hk hs
    obtain ⟨U,hU⟩ := enclose ho hk hs
    have := μ.property.1 U
    exact ⟨vectorAction (μ.val U), fun f hf => vector_eq μ f U (hU f hf)⟩
  refine ⟨fun φ _ => vector_eq μ φ, regular_of_action ho ha, vague_of_action ho ha, ?_⟩
  intro t ht x hx
  obtain ⟨U,hU⟩ := enclose ho (isCompact_closedBall x t) hx
  let φ := fun y => scaledMollifier d t (x-y)
  have hs := hU φ (kernel_support ht x)
  have hn (y : Ω) : 0 ≤ φ y.val := (scaledMollifier_properties d t ht).2.2.1 _
  change ‖byVector μ φ‖ ≤ byMeasure μ.variation φ
  rw [vector_eq μ φ U hs, byMeasure]
  refine VectorMeasure.norm_integral_le_integral_norm.trans ?_
  simp only [Real.norm_of_nonneg (hn _), ← μ.variation_restrict U]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy =>
    image_eq_zero_of_notMem_tsupport (f := fun y : Ω => φ y.val) (mt (@hs y) hy))]
  exact mul_le_of_le_one_left (integral_nonneg hn) opNorm_lsmul_le

theorem derivativeLimits : Spec.derivativeLimits := by
  intro d V _ _ _ Ω T S vs ho hT hw D
  have he (K : Set (E d)) (hk : IsCompact K) (hs : K ⊆ Ω) :
      ∀ᶠ t in 𝓝[>] (0 : ℝ), Set.EqOn (D t) (smooth S t) K := by
    obtain ⟨r, hr, hro⟩ := hk.exists_cthickening_subset_open ho hs
    filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds hr).filter_mono
      (nhdsWithin_le_nhds (s := Set.Ioi 0))] with t ht htr
    exact (commute Ω T S vs ho hT hw t ht).mono fun x hx =>
      (closedBall_subset_closedBall htr.le).trans ((closedBall_subset_cthickening hx r).trans hro)
  constructor
  · intro hv φ hf hc hs
    apply (hv φ hf hc hs).congr'
    filter_upwards [he _ hc hs] with t ht
    apply integral_congr_ae
    apply Eventually.of_forall
    intro y
    by_cases hy : y ∈ tsupport φ
    · simp only [ht hy]
    · simp [image_eq_zero_of_notMem_tsupport hy]
  intro u hu
  subst S
  refine ⟨?_, ?_, ?_⟩
  · intro hc K hk hs
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [he K hk hs, Metric.tendstoUniformlyOn_iff.mp
      (uniform Ω u ho hc K hk hs) ε hε] with t ht hb
    intro x hx
    rw [ht hx]
    exact hb x hx
  · intro p hp hpt hu K hk hs
    apply (localLp Ω u p ho hp hpt hu K hk hs).congr'
    filter_upwards [he K hk hs] with t ht
    apply eLpNorm_congr_ae
    filter_upwards [ae_restrict_mem hk.measurableSet] with x hx
    simp only [Pi.sub_apply, ht hx]
  · intro hΩ p hp hpt hu
    subst Ω
    have hall (t : ℝ) (ht : 0 < t) : D t = smooth (byFunction Set.univ u) t :=
      funext fun _ => commute _ _ _ _ ho hT hw t ht (Set.subset_univ _)
    obtain ⟨hm,hl⟩ := globalLp u p hp hpt hu
    refine ⟨fun t ht => (hall t ht).symm ▸ hm t ht, hl.congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [hall t ht]

end A056.Smoothing
