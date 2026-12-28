import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.StrongIntegral
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Tactic.Linarith

noncomputable section
open Filter MeasureTheory
open scoped Topology ENNReal
namespace FourVolumeAnalysis.AN17
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {m d : ℕ} {p C : ℝ} {f : Gradient m d → ℝ}
  {Zs : ℕ → GradientLp μ p m d} {Z : GradientLp μ p m d}

private theorem growth_integral (hp : 1 < p) (C : ℝ) (Y : GradientLp μ p m d) :
    Integrable (fun x => C * (1 + ‖Y x‖ ^ p)) μ ∧
    (∫ x, C * (1 + ‖Y x‖ ^ p) ∂μ) = C * ((∫ _ : Ω, (1 : ℝ) ∂μ) + ‖Y‖ ^ p) := by
  have h : 0 < p := zero_lt_one.trans hp
  have hn := (ENNReal.ofReal_pos.mpr h).ne'
  have hi := (Lp.memLp Y).integrable_norm_rpow hn ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal h.le] at hi
  refine ⟨((integrable_const (1 : ℝ)).add hi).const_mul C, ?_⟩
  have h0 : 0 ≤ ∫ x, ‖Y x‖ ^ p ∂μ := integral_nonneg fun _ => by positivity
  rw [integral_const_mul, integral_add (integrable_const _) hi, Lp.norm_def,
    (Lp.memLp Y).eLpNorm_eq_integral_rpow_norm hn ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal h.le, ENNReal.toReal_ofReal (Real.rpow_nonneg h0 _),
    Real.rpow_inv_rpow h0 h.ne']

private theorem strong_aux (hp : 1 < p) (hf : UpperSemicontinuous f)
    (hb : ∀ A, |f A| ≤ C * (1 + ‖A‖ ^ p))
    (hz : Tendsto (fun j => ‖Zs j - Z‖) atTop (𝓝 0)) :
    (∀ Y : GradientLp μ p m d, Integrable (fun x => f (Y x)) μ) ∧
    IsBoundedUnder (· ≥ ·) atTop (fun j => ∫ x, f (Zs j x) ∂μ) ∧
    ∀ b > ∫ x, f (Z x) ∂μ, ∀ᶠ j in atTop, (∫ x, f (Zs j x) ∂μ) < b := by
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp.le⟩
  have ht : Tendsto Zs atTop (𝓝 Z) := tendsto_iff_norm_sub_tendsto_zero.mpr hz
  let g := fun A : Gradient m d => C * (1 + ‖A‖ ^ p)
  have hg (Y : GradientLp μ p m d) : Integrable (fun x => g (Y x)) μ :=
    (growth_integral hp C Y).1
  have hi (Y : GradientLp μ p m d) : Integrable (fun x => f (Y x)) μ := by
    apply (hg Y).mono (hf.measurable.comp_aemeasurable
      (Lp.aestronglyMeasurable Y).aemeasurable).aestronglyMeasurable
    exact ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      exact (hb _).trans (le_abs_self _)
  have tg : Tendsto (fun j => ∫ x, g (Zs j x) ∂μ) atTop (𝓝 (∫ x, g (Z x) ∂μ)) := by
    simp only [g, (growth_integral hp C _).2]
    exact tendsto_const_nhds.mul (tendsto_const_nhds.add
      (ht.norm.rpow_const (Or.inr (zero_lt_one.trans hp).le)))
  refine ⟨hi, ?_, ?_⟩
  · obtain ⟨a, ha⟩ := tg.neg.isBoundedUnder_ge
    refine ⟨a, ?_⟩
    change ∀ᶠ j in atTop, a ≤ (∫ x, f (Zs j x) ∂μ)
    change ∀ᶠ j in atTop, a ≤ -(∫ x, g (Zs j x) ∂μ) at ha
    filter_upwards [ha] with j hj
    apply le_trans hj
    change -(∫ x, g (Zs j x) ∂μ) ≤ _
    rw [← integral_neg]
    exact integral_mono (hg _).neg (hi _) fun x => (abs_le.mp (hb _)).1
  intro b hb'
  by_contra hn
  have hfr : ∃ᶠ j in atTop, ¬ (∫ x, f (Zs j x) ∂μ) < b := not_eventually.mp hn
  choose φ hφ hbad using frequently_atTop.mp hfr
  have htφ : Tendsto φ atTop atTop := tendsto_atTop_mono hφ tendsto_id
  obtain ⟨ψ, hψ, hae⟩ := (tendstoInMeasure_of_tendsto_Lp (ht.comp htφ)).exists_seq_tendsto_ae
  let W := fun j => Zs (φ (ψ j))
  let D := fun Y : GradientLp μ p m d => fun x => g (Y x) - f (Y x)
  have hd (Y) : Integrable (D Y) μ := (hg Y).sub (hi Y)
  have hd0 (Y) (x) : 0 ≤ D Y x := sub_nonneg.mpr ((le_abs_self _).trans (hb _))
  let M := fun j => D (W j) ⊓ D Z
  have hm (j) : Integrable (M j) μ := (hd _).inf (hd _)
  have tm : Tendsto (fun j => ∫ x, M j x ∂μ) atTop (𝓝 (∫ x, D Z x ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (D Z)
      (fun j => (hm j).aestronglyMeasurable) (hd Z)
    · intro j
      filter_upwards with x
      change ‖min (D (W j) x) (D Z x)‖ ≤ _
      rw [Real.norm_of_nonneg (le_min (hd0 _ _) (hd0 _ _))]
      exact min_le_right _ _
    filter_upwards [hae] with x hx
    change Tendsto (fun j => W j x) atTop (𝓝 (Z x)) at hx
    apply tendsto_order.mpr
    constructor
    · intro a ha
      change a < g (Z x) - f (Z x) at ha
      obtain ⟨r, hr, hr'⟩ := exists_between (show f (Z x) < g (Z x) - a by linarith)
      have cg : Continuous g := by
        have hp0 := (zero_lt_one.trans hp).le
        unfold g
        fun_prop
      filter_upwards [hx.eventually (hf _ r hr),
        (cg.continuousAt.tendsto.comp hx).eventually
          (lt_mem_nhds (show a + r < g (Z x) by linarith))] with j hj hk
      apply lt_min _ ha
      change a < g (W j x) - f (W j x)
      change a + r < g (W j x) at hk
      linarith
    · exact fun a ha => Eventually.of_forall fun j => lt_of_le_of_lt (min_le_right _ _) ha
  have tw : Tendsto (fun j => ∫ x, g (W j x) ∂μ) atTop _ :=
    tg.comp (htφ.comp hψ.tendsto_atTop)
  have hlt : (∫ x, g (Z x) ∂μ) - (∫ x, D Z x ∂μ) < b := by
    unfold D
    rw [integral_sub (hg Z) (hi Z), sub_sub_cancel]
    exact hb'
  obtain ⟨j, hj⟩ := ((tw.sub tm).eventually (gt_mem_nhds hlt)).exists
  have hle : (∫ x, M j x ∂μ) ≤ ∫ x, D (W j) x ∂μ :=
    integral_mono (hm j) (hd _) inf_le_left
  unfold D at hle
  rw [integral_sub (hg _) (hi _)] at hle
  apply hbad (ψ j)
  change (∫ x, f (W j x) ∂μ) < b
  change (∫ x, g (W j x) ∂μ) - (∫ x, M j x ∂μ) < b at hj
  linarith

theorem integral_tendsto_of_strong :
  ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {m d : ℕ} {p C : ℝ} {f : Gradient m d → ℝ}
    {Zs : ℕ → GradientLp μ p m d} {Z : GradientLp μ p m d},
    1 < p → Continuous f → (∀ A, |f A| ≤ C * (1 + ‖A‖ ^ p)) →
    Tendsto (fun j => ‖Zs j - Z‖) atTop (𝓝 0) →
    (∀ Y : GradientLp μ p m d, Integrable (fun x => f (Y x)) μ) ∧
    Tendsto (fun j => ∫ x, f (Zs j x) ∂μ) atTop (𝓝 (∫ x, f (Z x) ∂μ)) := by
  intro Ω _ μ _ m d p C f Zs Z hp hf hb hz
  obtain ⟨hi, _, hu⟩ := strong_aux hp hf.upperSemicontinuous hb hz
  refine ⟨hi, tendsto_order.mpr ⟨?_, hu⟩⟩
  intro a ha
  have hn := (strong_aux hp hf.neg.upperSemicontinuous
    (C := C) (fun A => by simpa using hb A) hz).2.2
  simp only [Pi.neg_apply, integral_neg] at hn
  simpa using hn (-a) (neg_lt_neg ha)

theorem integral_limsup_le_of_strong :
  ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {m d : ℕ} {p C : ℝ} {f : Gradient m d → ℝ}
    {Zs : ℕ → GradientLp μ p m d} {Z : GradientLp μ p m d},
    1 < p → UpperSemicontinuous f → (∀ A, |f A| ≤ C * (1 + ‖A‖ ^ p)) →
    Tendsto (fun j => ‖Zs j - Z‖) atTop (𝓝 0) →
    (∀ Y : GradientLp μ p m d, Integrable (fun x => f (Y x)) μ) ∧
    limsup (fun j => ∫ x, f (Zs j x) ∂μ) atTop ≤ ∫ x, f (Z x) ∂μ := by
  intro Ω _ μ _ m d p C f Zs Z hp hf hb hz
  obtain ⟨hi, hl, hu⟩ := strong_aux hp hf hb hz
  refine ⟨hi, le_of_forall_gt fun b hb' => ?_⟩
  obtain ⟨a, ha, hab⟩ := exists_between hb'
  exact lt_of_le_of_lt (limsup_le_of_le hl.isCoboundedUnder_le
    ((hu a ha).mono fun _ hj => hj.le)) hab

end FourVolumeAnalysis.AN17
