import MathGenome.Internal.HarmonicAnalysis01.AN06.Convolution.Definitions
import MathGenome.Internal.HarmonicAnalysis01.AN06.Maximal.LebesguePoint
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Convolution.ScaledRecovery
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

open Filter Function MeasureTheory Metric Set
open scoped Topology
open AN06.Fourier (Euclidean)

namespace AN06.Convolution

noncomputable section

/-- Dilation with the inverse Jacobian factor for Lebesgue measure. -/
def scaledKernel {d : ℕ} {𝕜 : Type} [RCLike 𝕜]
    (k : Euclidean d → 𝕜) (ε : ℝ) (y : Euclidean d) : 𝕜 :=
  Specs.AN06.Convolution.scaledKernel k ε y

variable {d : ℕ} {𝕜 : Type} [RCLike 𝕜]
variable {k f : Euclidean d → 𝕜} {ε R : ℝ}

private theorem exists_support_subset_ball (hk : HasCompactSupport k) :
    ∃ R > 0, support k ⊆ ball 0 R := by
  obtain ⟨r, hr, hbound⟩ := hk.isBounded.exists_pos_norm_le
  refine ⟨r + 1, by positivity, fun y hy => mem_ball_zero_iff.mpr ?_⟩
  exact (hbound y (subset_tsupport k hy)).trans_lt (lt_add_one r)

private theorem scaledKernel_support (hR : support k ⊆ ball 0 R) (hε : 0 < ε) :
    support (scaledKernel k ε) ⊆ ball 0 (R * ε) := by
  intro y hy
  have hy' : ε⁻¹ • y ∈ support k := by
    contrapose! hy
    simp [scaledKernel, Specs.AN06.Convolution.scaledKernel, notMem_support.mp hy]
  rw [mem_ball_zero_iff]
  calc
    ‖y‖ = ‖ε • (ε⁻¹ • y)‖ := by rw [smul_inv_smul₀ hε.ne']
    _ = ε * ‖ε⁻¹ • y‖ := by rw [norm_smul, Real.norm_of_nonneg hε.le]
    _ < ε * R := mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp (hR hy')) hε
    _ = R * ε := mul_comm ..

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

private theorem aestronglyMeasurable_scaledKernel (hk : AEMeasurable k volume)
    (hε : 0 < ε) : AEStronglyMeasurable (scaledKernel k ε) volume := by
  have hdilate : QuasiMeasurePreserving (fun y : Euclidean d => ε⁻¹ • y) volume volume :=
    Measure.quasiMeasurePreserving_smul _ (inv_ne_zero hε.ne')
  exact (hk.aestronglyMeasurable.comp_quasiMeasurePreserving hdilate).const_smul _

omit [MeasurableSpace 𝕜] [BorelSpace 𝕜] in
private theorem ae_norm_le_essSup (hk : BddAbove (range fun y => ‖k y‖)) :
    ∀ᵐ y ∂volume, ‖k y‖ ≤ essSup (fun y => ‖k y‖) volume := by
  obtain ⟨M, hM⟩ := hk
  exact ae_le_essSup ⟨M, eventually_map.mpr (Eventually.of_forall fun y => hM (mem_range_self y))⟩

omit [MeasurableSpace 𝕜] [BorelSpace 𝕜] in
private theorem ae_norm_scaledKernel_le (hk : BddAbove (range fun y => ‖k y‖))
    (hε : 0 < ε) :
    ∀ᵐ y ∂volume, ‖scaledKernel k ε y‖ ≤
      essSup (fun y => ‖k y‖) volume * (ε ^ d)⁻¹ := by
  have hq : QuasiMeasurePreserving (fun y : Euclidean d => ε⁻¹ • y) volume volume :=
    Measure.quasiMeasurePreserving_smul _ (inv_ne_zero hε.ne')
  have hc : 0 ≤ (ε ^ d)⁻¹ := by positivity
  filter_upwards [hq.ae (ae_norm_le_essSup hk)] with y hy
  change ‖((ε ^ d)⁻¹ : ℝ) • k (ε⁻¹ • y)‖ ≤ _
  rw [norm_smul, Real.norm_of_nonneg hc, mul_comm (essSup _ _)]
  exact mul_le_mul_of_nonneg_left hy hc

private theorem scaledKernel_integrable (hk : AEMeasurable k volume)
    (hb : BddAbove (range fun y => ‖k y‖)) (hs : support k ⊆ ball 0 R) (hε : 0 < ε) :
    Integrable (scaledKernel k ε) volume := by
  apply (integrableOn_iff_integrable_of_support_subset (scaledKernel_support hs hε)).mp
  exact Measure.integrableOn_of_bounded measure_ball_ne_top
    (aestronglyMeasurable_scaledKernel hk hε)
    (ae_restrict_of_ae (ae_norm_scaledKernel_le hb hε))

omit [MeasurableSpace 𝕜] [BorelSpace 𝕜] in
private theorem scaledKernel_integral (hε : 0 < ε) :
    ∫ y, scaledKernel k ε y ∂volume = ∫ y, k y ∂volume := by
  change (∫ y, ((ε ^ d)⁻¹ : ℝ) • k (ε⁻¹ • y) ∂volume) = _
  rw [integral_smul, Measure.integral_comp_inv_smul_of_nonneg volume k hε.le]
  rw [show Module.finrank ℝ (Euclidean d) = d from finrank_euclideanSpace_fin,
    smul_smul, inv_mul_cancel₀ (pow_ne_zero _ hε.ne'), one_smul]

omit [MeasurableSpace 𝕜] [BorelSpace 𝕜] in
private theorem reflected_scaledKernel_support {x : Euclidean d}
    (hs : support k ⊆ ball 0 R) (hε : 0 < ε) :
    support (fun y => scaledKernel k ε (x - y)) ⊆ ball x (R * ε) := by
  intro y hy
  have hnorm := mem_ball_zero_iff.mp (scaledKernel_support hs hε hy)
  rwa [mem_ball, dist_comm, dist_eq_norm]

omit [MeasurableSpace 𝕜] [BorelSpace 𝕜] in
private theorem integrableOn_ball_of_locallyIntegrable (hf : LocallyIntegrable f volume)
    (x : Euclidean d) (r : ℝ) : IntegrableOn f (ball x r) volume :=
  (hf.integrableOn_isCompact (isCompact_closedBall x r)).mono_set ball_subset_closedBall

private theorem reflected_scaledKernel_mul_integrable
    (hk : AEMeasurable k volume) (hb : BddAbove (range fun y => ‖k y‖))
    (hs : support k ⊆ ball 0 R) (hf : LocallyIntegrable f volume)
    (hε : 0 < ε) (x : Euclidean d) :
    Integrable (fun y => scaledKernel k ε (x - y) * f y) volume := by
  have hmem := reflected_scaledKernel_support (x := x) hs hε
  apply (integrableOn_iff_integrable_of_support_subset
    (show support (fun y => scaledKernel k ε (x - y) * f y) ⊆ ball x (R * ε) from
      fun y hy => hmem (left_ne_zero_of_mul (mem_support.mp hy)))).mp
  have hi := integrableOn_ball_of_locallyIntegrable hf x (R * ε)
  have ha := (volume : Measure (Euclidean d)).measurePreserving_sub_left x
  have hm : AEStronglyMeasurable (fun y => scaledKernel k ε (x - y)) volume :=
    (aestronglyMeasurable_scaledKernel hk hε).comp_quasiMeasurePreserving ha.quasiMeasurePreserving
  exact hi.bdd_mul hm.restrict
    (ae_restrict_of_ae (ha.quasiMeasurePreserving.ae (ae_norm_scaledKernel_le hb hε)))

private theorem scaledKernel_mul_integrable
    (hk : AEMeasurable k volume) (hb : BddAbove (range fun y => ‖k y‖))
    (hs : support k ⊆ ball 0 R) (hf : LocallyIntegrable f volume)
    (hε : 0 < ε) (x : Euclidean d) :
    Integrable (fun y => scaledKernel k ε y * f (x - y)) volume := by
  simpa only [sub_sub_cancel] using
    (reflected_scaledKernel_mul_integrable hk hb hs hf hε x).comp_sub_left x

/-- The scaled convolution is absolutely integrable at each point and positive scale. -/
theorem scaledConvolutionExistsAt :
  ∀ {d : ℕ} [NeZero d] {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    (k f : Euclidean d → 𝕜), AEMeasurable k volume →
    BddAbove (range fun y => ‖k y‖) →
    HasCompactSupport k → LocallyIntegrable f volume →
    ∀ ε > 0, ∀ x, convolutionExistsAt (scaledKernel k ε) f x := by
  intro d hd 𝕜 h𝕜 hmeas hborel k f hk hb hcompact hf ε hε x
  obtain ⟨R, _, hs⟩ := exists_support_subset_ball hcompact
  exact scaledKernel_mul_integrable hk hb hs hf hε x

private theorem scaledConvolution_sub_eq_integral
    (hk : AEMeasurable k volume) (hb : BddAbove (range fun y => ‖k y‖))
    (h₁ : (∫ y, k y ∂volume) = 1) (hs : support k ⊆ ball 0 R)
    (hf : LocallyIntegrable f volume) (hε : 0 < ε) (x : Euclidean d) :
    convolution (scaledKernel k ε) f x - f x =
      ∫ y, scaledKernel k ε (x - y) * (f y - f x) ∂volume := by
  have hm := scaledKernel_integrable hk hb hs hε
  have hi := scaledKernel_mul_integrable hk hb hs hf hε x
  have hp := (volume : Measure (Euclidean d)).measurePreserving_sub_left x
  have hchange := hp.integral_comp (Homeomorph.subLeft x).measurableEmbedding
    (fun y => scaledKernel k ε y * (f (x - y) - f x))
  simp only [sub_sub_cancel] at hchange
  rw [hchange]
  simp_rw [mul_sub]
  rw [integral_sub hi (hm.mul_const _), integral_mul_const, scaledKernel_integral hε, h₁, one_mul]
  rfl

/-- The error is controlled by the oscillation integral over the ball of radius `R * ε`. -/
theorem scaledConvolutionErrorLe :
  ∀ {d : ℕ} [NeZero d] {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    (k f : Euclidean d → 𝕜), AEMeasurable k volume →
    BddAbove (range fun y => ‖k y‖) →
    (∫ y, k y ∂volume) = 1 → LocallyIntegrable f volume →
    ∀ R > 0, Function.support k ⊆ Metric.ball 0 R →
    ∀ ε > 0, ∀ x,
      ‖convolution (scaledKernel k ε) f x - f x‖ ≤
        essSup (fun y => ‖k y‖) volume * (ε ^ d)⁻¹ *
          ∫ y in Metric.ball x (R * ε), ‖f y - f x‖ ∂volume := by
  intro d hd 𝕜 h𝕜 hmeas hborel k f hk hb h₁ hf R _ hs ε hε x
  rw [scaledConvolution_sub_eq_integral hk hb h₁ hs hf hε x]
  let C := essSup (fun y => ‖k y‖) (volume : Measure (Euclidean d)) * (ε ^ d)⁻¹
  let B := ball x (R * ε)
  let g := fun y => scaledKernel k ε (x - y) * (f y - f x)
  have hg' : ∀ y, y ∉ B → g y = 0 := by
    intro y hy
    have hzero : scaledKernel k ε (x - y) = 0 :=
      notMem_support.mp fun hy' => hy (reflected_scaledKernel_support hs hε hy')
    simp [g, hzero]
  have hloc := hf.sub (continuous_const (y := f x)).locallyIntegrable
  have hg : Integrable g volume := reflected_scaledKernel_mul_integrable hk hb hs hloc hε x
  have hnorm : IntegrableOn (fun y => ‖f y - f x‖) B volume :=
    (integrableOn_ball_of_locallyIntegrable hloc x (R * ε)).norm
  have hp := (volume : Measure (Euclidean d)).measurePreserving_sub_left x
  have hbound : ∀ᵐ y ∂(volume.restrict B), ‖g y‖ ≤ C * ‖f y - f x‖ := by
    filter_upwards [ae_restrict_of_ae (hp.quasiMeasurePreserving.ae
      (ae_norm_scaledKernel_le hb hε))] with y hy
    exact (norm_mul _ _).le.trans (mul_le_mul_of_nonneg_right hy (norm_nonneg _))
  change ‖∫ y, g y ∂volume‖ ≤ C * ∫ y in B, ‖f y - f x‖ ∂volume
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hg', ← integral_const_mul]
  exact (norm_integral_le_integral_norm _).trans
    (integral_mono_ae hg.norm.integrableOn (hnorm.const_mul C) hbound)

private theorem volume_ball_scaling (x : Euclidean d) {r : ℝ} (hr : 0 < r) :
    volume.real (ball x r) = r ^ d * volume.real (ball (0 : Euclidean d) 1) := by
  simp only [measureReal_def, Measure.addHaar_ball_of_pos volume x hr,
    show Module.finrank ℝ (Euclidean d) = d from finrank_euclideanSpace_fin,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le _)]

private theorem volume_ball_real_ne_zero (x : Euclidean d) {r : ℝ} (hr : 0 < r) :
    volume.real (ball x r) ≠ 0 :=
  (measureReal_ne_zero_iff measure_ball_ne_top).mpr (measure_ball_pos volume x hr).ne'

private theorem scaledConvolutionErrorLe_average [NeZero d]
    (hk : AEMeasurable k volume) (hb : BddAbove (range fun y => ‖k y‖))
    (h₁ : (∫ y, k y ∂volume) = 1) (hf : LocallyIntegrable f volume)
    (hR : 0 < R) (hs : support k ⊆ ball 0 R) (hε : 0 < ε) (x : Euclidean d) :
    ‖convolution (scaledKernel k ε) f x - f x‖ ≤
      (essSup (fun y => ‖k y‖) volume * R ^ d * volume.real (ball (0 : Euclidean d) 1)) *
        ((volume.real (ball x (R * ε)))⁻¹ * ∫ y in ball x (R * ε), ‖f y - f x‖ ∂volume) := by
  have hball := mul_pos hR hε
  have hvol := volume_ball_real_ne_zero x hball
  have hscale : (ε ^ d)⁻¹ * volume.real (ball x (R * ε)) =
      R ^ d * volume.real (ball (0 : Euclidean d) 1) := by
    rw [volume_ball_scaling x hball, mul_pow, mul_comm (R ^ d) (ε ^ d),
      ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hε.ne'), one_mul]
  rw [mul_assoc (essSup _ _) (R ^ d), ← hscale, ← mul_assoc (essSup _ _) (ε ^ d)⁻¹,
    mul_assoc (_ * (ε ^ d)⁻¹) (volume.real _),
    ← mul_assoc (volume.real _) (volume.real _)⁻¹, mul_inv_cancel₀ hvol, one_mul]
  exact scaledConvolutionErrorLe k f hk hb h₁ hf R hR hs ε hε x

/-- A bounded compactly supported mass-one kernel recovers each Lebesgue point. -/
theorem scaledConvolutionTendsto :
  ∀ {d : ℕ} [NeZero d] {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    (k f : Euclidean d → 𝕜), AEMeasurable k volume →
    BddAbove (range fun y => ‖k y‖) →
    HasCompactSupport k → (∫ y, k y ∂volume) = 1 →
    ∀ (hf : LocallyIntegrable f volume) (x : Euclidean d),
      AN06.Maximal.IsLebesguePoint f hf x →
      Tendsto (fun ε => convolution (scaledKernel k ε) f x) (𝓝[>] (0 : ℝ)) (𝓝 (f x)) := by
  intro d hd 𝕜 h𝕜 hmeas hborel k f hk hb hcompact h₁ hf x hx
  obtain ⟨R, hR, hs⟩ := exists_support_subset_ball hcompact
  have hεpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  have hzero : Tendsto (fun ε : ℝ => R * ε) (𝓝 0) (𝓝 (R * 0)) :=
    tendsto_id.const_mul R
  have hdilate : Tendsto (fun ε : ℝ => R * ε) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa only [mul_zero] using hzero.mono_left nhdsWithin_le_nhds,
        hεpos.mono fun ε hε => mul_pos hR hε⟩
  unfold AN06.Maximal.IsLebesguePoint Specs.AN06.Maximal.IsLebesguePoint at hx
  let C := essSup (fun y => ‖k y‖) volume * R ^ d * volume.real (ball (0 : Euclidean d) 1)
  have hlim : Tendsto (fun ε : ℝ => C *
        ((volume.real (ball x (R * ε)))⁻¹ * ∫ y in ball x (R * ε), ‖f y - f x‖ ∂volume))
        (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero, comp_apply] using (hx.comp hdilate).const_mul C
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (hεpos.mono fun ε hε => scaledConvolutionErrorLe_average hk hb h₁ hf hR hs hε x) hlim

/-- Continuous data are recovered uniformly on every compact set. -/
theorem scaledConvolutionTendstoUniformlyOn :
  ∀ {d : ℕ} [NeZero d] {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    (k f : Euclidean d → 𝕜), AEMeasurable k volume →
    BddAbove (range fun y => ‖k y‖) →
    HasCompactSupport k → (∫ y, k y ∂volume) = 1 → Continuous f →
    ∀ K : Set (Euclidean d), IsCompact K →
      TendstoUniformlyOn (fun ε => convolution (scaledKernel k ε) f) f (𝓝[>] (0 : ℝ)) K := by
  intro d hd 𝕜 h𝕜 hmeas hborel k f hk hb hcompact h₁ hf K hK
  obtain ⟨R, hR, hs⟩ := exists_support_subset_ball hcompact
  let C := essSup (fun y => ‖k y‖) volume * R ^ d * volume.real (ball (0 : Euclidean d) 1)
  have hS : 0 ≤ essSup (fun y => ‖k y‖) volume := by
    obtain ⟨y, hy⟩ := (ae_norm_le_essSup hb).exists
    exact (norm_nonneg (k y)).trans hy
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg hS (pow_nonneg hR.le _)) measureReal_nonneg
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro η hη
  let δ := η / (C + 1)
  have hδ : 0 < δ := div_pos hη (by positivity)
  obtain ⟨r, hr, hmod⟩ := Metric.mem_uniformity_dist.mp
    (hK.uniformContinuousAt_of_continuousAt f (fun _ _ => hf.continuousAt)
      (Metric.dist_mem_uniformity hδ))
  have hεpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  have hεsmall : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < r / R :=
    (eventually_lt_nhds (div_pos hr hR)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hεpos, hεsmall] with ε hε hsmall x hx
  let B := ball x (R * ε)
  have hvol := volume_ball_real_ne_zero x (mul_pos hR hε)
  have hi : IntegrableOn (fun y => ‖f y - f x‖) B volume :=
    (integrableOn_ball_of_locallyIntegrable
      (hf.sub continuous_const).locallyIntegrable x (R * ε)).norm
  have hosci : ∀ y ∈ B, ‖f y - f x‖ ≤ δ := by
    intro y hy
    have hrad : R * ε < r := by simpa only [mul_comm ε R] using (lt_div_iff₀ hR).mp hsmall
    have hxy : dist x y < r := (dist_comm x y).trans_lt ((mem_ball.mp hy).trans hrad)
    have hfx : dist (f x) (f y) < δ := hmod hxy hx
    rw [dist_comm, dist_eq_norm] at hfx
    exact hfx.le
  have hmean : (volume.real B)⁻¹ * ∫ y in B, ‖f y - f x‖ ∂volume ≤ δ := by
    calc
      _ ≤ (volume.real B)⁻¹ * ∫ _ in B, δ ∂volume := by
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr measureReal_nonneg)
        exact integral_mono_ae hi (integrableOn_const (measure_ball_ne_top))
          ((ae_restrict_mem measurableSet_ball).mono hosci)
      _ = δ := by
        rw [setIntegral_const, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hvol, one_mul]
  rw [dist_comm, dist_eq_norm]
  calc
    _ ≤ C * ((volume.real B)⁻¹ * ∫ y in B, ‖f y - f x‖ ∂volume) :=
      scaledConvolutionErrorLe_average hk hb h₁ hf.locallyIntegrable hR hs hε x
    _ ≤ C * δ := mul_le_mul_of_nonneg_left hmean hC
    _ < (C + 1) * δ := mul_lt_mul_of_pos_right (lt_add_one C) hδ
    _ = η := by
      dsimp [δ]
      rw [mul_div_cancel₀ _ (show C + 1 ≠ 0 by positivity)]

end

end AN06.Convolution
