import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.JointApproximation
import Mathlib.Topology.Metrizable.Uniformity

open Filter MeasureTheory TopologicalSpace
open scoped Topology BoundedContinuousFunction

namespace ComplexShiftLimits.JointApproximation

private theorem integral_difference_le
    {Ω P E : Type} [MeasurableSpace Ω]
    [PseudoMetricSpace P] [MeasurableSpace P] [BorelSpace P]
    [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology P]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → P} {Y W : Ω → E} (hX : AEMeasurable X μ)
    (hY : AEMeasurable Y μ) (hW : AEMeasurable W μ)
    {f : (P × E) →ᵇ ℝ} {L : NNReal} (hL : LipschitzWith L f)
    {M ε : ℝ} (hM : ∀ x y, dist (f x) (f y) ≤ M) (hM₀ : 0 ≤ M) (hε : 0 ≤ ε) :
    |(∫ ω, f (X ω, Y ω) ∂μ) - ∫ ω, f (X ω, W ω) ∂μ|
      ≤ (L : ℝ) * ε + M * μ.real {ω | ε < dist (Y ω) (W ω)} := by
  let g : Ω → ℝ := fun ω => f (X ω, Y ω)
  let k : Ω → ℝ := fun ω => f (X ω, W ω)
  have hg : Integrable g μ :=
    Integrable.of_bound (f.continuous.measurable.comp_aemeasurable (hX.prodMk hY)).aestronglyMeasurable
      ‖f‖ (ae_of_all _ fun ω => f.norm_coe_le_norm _)
  have hk : Integrable k μ :=
    Integrable.of_bound (f.continuous.measurable.comp_aemeasurable (hX.prodMk hW)).aestronglyMeasurable
      ‖f‖ (ae_of_all _ fun ω => f.norm_coe_le_norm _)
  have hint : Integrable (fun ω => ‖g ω - k ω‖) μ := (hg.sub hk).norm
  -- Split using the measurable real-valued test difference.
  let s : Set Ω := {ω | (L : ℝ) * ε < ‖g ω - k ω‖}
  have hs : NullMeasurableSet s μ :=
    nullMeasurableSet_lt aemeasurable_const hint.aemeasurable
  have hsub : s ⊆ {ω | ε < dist (Y ω) (W ω)} := by
    intro ω hω
    by_contra! h
    have hdist : dist (X ω, Y ω) (X ω, W ω) ≤ ε := by
      rw [Prod.dist_eq, dist_self, max_le_iff]
      exact ⟨hε, le_of_not_gt h⟩
    have hb := hL.dist_le_mul_of_le hdist
    rw [dist_eq_norm] at hb
    exact (not_lt_of_ge hb) hω
  have hnear : (∫ ω in sᶜ, ‖g ω - k ω‖ ∂μ) ≤ ∫ _ in sᶜ, (L : ℝ) * ε ∂μ := by
    refine setIntegral_mono_on₀ hint.integrableOn integrableOn_const hs.compl ?_
    exact fun _ hω => le_of_not_gt hω
  have hfar : (∫ ω in s, ‖g ω - k ω‖ ∂μ) ≤ ∫ _ in s, M ∂μ :=
    setIntegral_mono hint.integrableOn integrableOn_const fun ω => by
      simpa only [dist_eq_norm] using hM (X ω, Y ω) (X ω, W ω)
  change |(∫ ω, g ω ∂μ) - ∫ ω, k ω ∂μ| ≤ _
  rw [← integral_sub hg hk, ← Real.norm_eq_abs]
  calc
    ‖∫ ω, g ω - k ω ∂μ‖ ≤ ∫ ω, ‖g ω - k ω‖ ∂μ := norm_integral_le_integral_norm _
    _ = (∫ ω in s, ‖g ω - k ω‖ ∂μ) + ∫ ω in sᶜ, ‖g ω - k ω‖ ∂μ :=
      (integral_add_compl₀ hs hint).symm
    _ ≤ (∫ _ in s, M ∂μ) + ∫ _ in sᶜ, (L : ℝ) * ε ∂μ := add_le_add hfar hnear
    _ = μ.real s * M + μ.real sᶜ * ((L : ℝ) * ε) := by
      simp only [integral_const, measureReal_restrict_apply, MeasurableSet.univ, Set.univ_inter,
        smul_eq_mul]
    _ ≤ (L : ℝ) * ε + M * μ.real s := by
      have h := mul_le_mul_of_nonneg_right (measureReal_le_one (μ := μ) (s := sᶜ))
        (mul_nonneg L.coe_nonneg hε)
      rw [one_mul] at h
      linarith [mul_comm (μ.real s) M]
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left (measureReal_mono (μ := μ) hsub) hM₀)

/-- Keep the full base pair when adjoining observations approximated from its
second coordinate. A finite vector can be used as the observation space. -/
theorem jointApproximation : JointApproximationSpec.jointApproximation := by
  intro Ω Ω₀ A R E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ μ μ₀ _ _ X X₀ Y Y₀ F hF hY hY₀ hX h₀ htail
  let : PseudoMetricSpace (A × R) := pseudoMetrizableSpacePseudoMetric (A × R)
  let W (b n : ℕ) (ω : Ω n) : E := F b (X n ω).2
  let W₀ (b : ℕ) (ω : Ω₀) : E := F b (X₀ ω).2
  have hW b n : AEMeasurable (W b n) (μ n) :=
    (hF b).measurable.comp_aemeasurable (hX.forall_aemeasurable n).snd
  have hW₀ b : AEMeasurable (W₀ b) μ₀ :=
    (hF b).measurable.comp_aemeasurable hX.aemeasurable_limit.snd
  have hpair n : AEMeasurable (fun ω => (X n ω, Y n ω)) (μ n) :=
    (hX.forall_aemeasurable n).prodMk (hY n)
  have hpair₀ : AEMeasurable (fun ω => (X₀ ω, Y₀ ω)) μ₀ :=
    hX.aemeasurable_limit.prodMk hY₀
  refine ⟨hpair, hpair₀, tendsto_iff_forall_lipschitz_integral_tendsto.mpr ?_⟩
  rintro f ⟨C, hC⟩ ⟨L, hL⟩
  let test : ((A × R) × E) →ᵇ ℝ := ⟨⟨f, hL.continuous⟩, ⟨C, hC⟩⟩
  let M : ℝ := max C 0
  have hM : ∀ x y, dist (test x) (test y) ≤ M := fun x y => (hC x y).trans (le_max_left _ _)
  have hM₀ : 0 ≤ M := le_max_right _ _
  have hmap₀ : ∫ ω, f ω ∂μ₀.map (fun ω => (X₀ ω, Y₀ ω)) =
      ∫ ω, f (X₀ ω, Y₀ ω) ∂μ₀ := integral_map hpair₀ hL.continuous.measurable.aestronglyMeasurable
  have hmap n : ∫ ω, f ω ∂(μ n).map (fun ω => (X n ω, Y n ω)) =
      ∫ ω, f (X n ω, Y n ω) ∂(μ n) := integral_map (hpair n) hL.continuous.measurable.aestronglyMeasurable
  simp only [ProbabilityMeasure.coe_mk, hmap, hmap₀, Metric.tendsto_nhds, Real.dist_eq]
  intro η hη
  let ε : ℝ := η / (6 * ((L : ℝ) + 1))
  let δ : ℝ := η / (6 * (M + 1))
  have hε : 0 < ε := div_pos hη (by positivity)
  have hδ : 0 < δ := div_pos hη (by positivity)
  have hLε : (L : ℝ) * ε ≤ η / 6 := by
    have he : ε * (6 * ((L : ℝ) + 1)) = η :=
      div_mul_cancel₀ _ (by positivity)
    nlinarith [hε.le]
  have hMδ : M * δ ≤ η / 6 := by
    have he : δ * (6 * (M + 1)) = η := div_mul_cancel₀ _ (by positivity)
    nlinarith [hδ.le]
  have hlim : ∀ᶠ b in atTop, μ₀.real {ω | ε ≤ dist (W₀ b ω) (Y₀ ω)} < δ :=
    ((tendstoInMeasure_iff_measureReal_dist.mp h₀) ε hε).eventually_lt_const hδ
  have hrow : ∀ᶠ b in atTop,
      limsup (fun n => (μ n).real {ω | ε < dist (Y n ω) (W b n ω)}) atTop < δ :=
    (htail ε hε).eventually_lt_const hδ
  obtain ⟨b, hb₀, hb⟩ := (hlim.and hrow).exists
  have hb' : ∀ᶠ n in atTop, (μ n).real {ω | ε < dist (Y n ω) (W b n ω)} < δ := by
    refine eventually_lt_of_limsup_lt hb ?_
    exact isBoundedUnder_of_eventually_le (a := 1) (.of_forall fun _ => measureReal_le_one)
  have hfixed : TendstoInDistribution (fun n ω => (X n ω, W b n ω)) atTop
      (fun ω => (X₀ ω, W₀ b ω)) μ μ₀ :=
    hX.continuous_comp (g := fun x : A × R => (x, F b x.2))
      (continuous_id.prodMk ((hF b).comp continuous_snd))
  have hmiddle := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    hfixed.forall_aemeasurable hfixed.aemeasurable_limit).mp hfixed test
  have hmiddle' := (Metric.tendsto_nhds.mp hmiddle) (η / 3) (by positivity)
  filter_upwards [hb', hmiddle'] with n hn hmid
  rw [Real.dist_eq] at hmid
  have hout := integral_difference_le (μ n) (hX.forall_aemeasurable n) (hY n) (hW b n)
    (f := test) hL hM hM₀ hε.le
  have hin := integral_difference_le μ₀ hX.aemeasurable_limit (hW₀ b) hY₀
    (f := test) hL hM hM₀ hε.le
  have h₁ := (mul_le_mul_of_nonneg_left hn.le hM₀).trans hMδ
  have h₂ : M * μ₀.real {ω | ε < dist (W₀ b ω) (Y₀ ω)} ≤ η / 6 := by
    have hsub : {ω | ε < dist (W₀ b ω) (Y₀ ω)} ⊆ {ω | ε ≤ dist (W₀ b ω) (Y₀ ω)} :=
      by
        intro ω hw
        exact (show ε < dist (W₀ b ω) (Y₀ ω) from hw).le
    exact (mul_le_mul_of_nonneg_left ((measureReal_mono (μ := μ₀) hsub).trans hb₀.le) hM₀).trans hMδ
  change |(∫ ω, f (X n ω, W b n ω) ∂(μ n)) - ∫ ω, f (X₀ ω, W₀ b ω) ∂μ₀| < _ at hmid
  change |(∫ ω, f (X n ω, Y n ω) ∂(μ n)) - ∫ ω, f (X n ω, W b n ω) ∂(μ n)| ≤ _ at hout
  change |(∫ ω, f (X₀ ω, W₀ b ω) ∂μ₀) - ∫ ω, f (X₀ ω, Y₀ ω) ∂μ₀| ≤ _ at hin
  have hsplit := abs_sub_le (∫ ω, f (X n ω, Y n ω) ∂(μ n))
    (∫ ω, f (X n ω, W b n ω) ∂(μ n)) (∫ ω, f (X₀ ω, Y₀ ω) ∂μ₀)
  have hsplit₀ := abs_sub_le (∫ ω, f (X n ω, W b n ω) ∂(μ n))
    (∫ ω, f (X₀ ω, W₀ b ω) ∂μ₀) (∫ ω, f (X₀ ω, Y₀ ω) ∂μ₀)
  linarith

end ComplexShiftLimits.JointApproximation
