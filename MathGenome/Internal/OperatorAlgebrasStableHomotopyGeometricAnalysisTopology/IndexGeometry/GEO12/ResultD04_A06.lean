import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultD04_A06
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.GaussianEntropy
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.Calculus.ContDiff.RCLike
noncomputable section
open MeasureTheory Real Filter Topology
open scoped ContDiff InnerProductSpace
namespace IndexGeometry.GEO12.ChartEntropy
open Gaussian
variable {n : ℕ}

private lemma envelope {X : Type} [MeasurableSpace X] {μ : Measure X}
    {f : ℕ → X → ℝ} (hi : ∀ i, Integrable (f i) μ) (hn : ∀ i x, 0 ≤ f i x)
    (hs : Summable (fun i => ∫ x, f i x ∂μ)) :
    ∃ b : X → ℝ, Integrable b μ ∧ ∀ᵐ x ∂μ,
      Tendsto (fun i => f i x) atTop (𝓝 0) ∧ ∀ i, f i x ≤ b x := by
  let F := fun x => ∑' i, ENNReal.ofReal (f i x)
  have hm : AEMeasurable F μ := AEMeasurable.tsum fun i =>
    (hi i).aemeasurable.ennreal_ofReal
  have hf : (∫⁻ x, F x ∂μ) ≠ ⊤ := by
    unfold F
    rw [lintegral_tsum (fun i => (hi i).aemeasurable.ennreal_ofReal)]
    simp_rw [← ofReal_integral_eq_lintegral_ofReal (hi _) (ae_of_all _ (hn _))]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => integral_nonneg (hn i)) hs]
    exact ENNReal.ofReal_ne_top
  refine ⟨fun x => (F x).toReal, ?_, ?_⟩
  · exact integrable_toReal_of_lintegral_ne_top hm hf
  filter_upwards [ae_lt_top' hm hf] with x hx
  have h : Summable (fun i => f i x) := by
    have h' := ENNReal.summable_toReal hx.ne
    simpa only [ENNReal.toReal_ofReal (hn _ _)] using h'
  refine ⟨h.tendsto_atTop_zero, fun i => ?_⟩
  simpa only [ENNReal.toReal_ofReal (hn _ _)] using
    ENNReal.toReal_mono hx.ne (ENNReal.le_tsum (f := fun i => ENNReal.ofReal (f i x)) i)

private lemma fatou {X : Type} [MeasurableSpace X] {μ : Measure X}
    {f : ℕ → X → ℝ} {g : X → ℝ} {b : ℕ → ℝ} {c : ℝ}
    (hi : ∀ i, Integrable (f i) μ) (hn : ∀ i x, 0 ≤ f i x)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun i => f i x) atTop (𝓝 (g x)))
    (hb : ∀ᶠ i in atTop, (∫ x, f i x ∂μ) ≤ b i) (hc : Tendsto b atTop (𝓝 c)) :
    Integrable g μ ∧ (∫ x, g x ∂μ) ≤ c := by
  have h0 : 0 ≤ᵐ[μ] g := ht.mono fun x h => ge_of_tendsto h (Eventually.of_forall fun i => hn i x)
  have hm : AEStronglyMeasurable g μ :=
    aestronglyMeasurable_of_tendsto_ae _ (fun i => (hi i).1) ht
  have h : (∫⁻ x, ENNReal.ofReal (g x) ∂μ) ≤ ENNReal.ofReal c := by
    refine le_trans (lintegral_mono_ae ?_) ((lintegral_liminf_le'
      (fun i => (hi i).aemeasurable.ennreal_ofReal) (u := atTop)).trans ?_)
    · filter_upwards [ht] with x hx
      exact ((ENNReal.tendsto_ofReal hx).liminf_eq).ge
    · rw [← (ENNReal.tendsto_ofReal hc).liminf_eq]
      refine liminf_le_liminf ?_
      filter_upwards [hb] with i hi'
      rw [← ofReal_integral_eq_lintegral_ofReal (hi i) (ae_of_all _ (hn i))]
      exact ENNReal.ofReal_le_ofReal hi'
  have hg : Integrable g μ :=
    ⟨hm, (hasFiniteIntegral_iff_ofReal h0).mpr (h.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hg h0] at h
  exact ⟨hg, (ENNReal.ofReal_le_ofReal_iff (ge_of_tendsto hc
    (hb.mono fun i hi' => (integral_nonneg (hn i)).trans hi'))).mp h⟩

private lemma local_bounds (n : ℕ) :
    ∃ B ε : ℝ, 0 < B ∧ 0 < ε ∧ ε ≤ 1/2 ∧
    ∀ A : MetricOp n, ‖A - ContinuousLinearMap.id ℝ (Space n)‖ ≤ ε →
      ContDiffAt ℝ ∞ logRoot A ∧ ‖fderiv ℝ logRoot A‖ ≤ B ∧
      |logRoot A| ≤ B * ‖A - ContinuousLinearMap.id ℝ (Space n)‖ := by
  let I := ContinuousLinearMap.id ℝ (Space n)
  let D := fun A : MetricOp n => Matrix.det (Matrix.of fun i j : Fin n =>
    ⟪EuclideanSpace.single i (1 : ℝ), A (EuclideanSpace.single j 1)⟫_ℝ)
  have hD : ContDiff ℝ ∞ D := by
    simp only [D, Matrix.det_apply', Matrix.of_apply]
    simp_rw [← innerSL_apply_apply]
    fun_prop
  have hI : D I = 1 := by
    unfold D
    convert Matrix.det_one (R := ℝ) (n := Fin n) using 2
    ext i j
    simp [I, EuclideanSpace.inner_single_left, Matrix.one_apply]
  have sm (A : MetricOp n) (h : D A ≠ 0) : ContDiffAt ℝ ∞ logRoot A :=
    ((hD.contDiffAt.log h).div_const 4)
  have h := sm I (by simp [hI])
  obtain ⟨L,s,hs,hl⟩ := (h.of_le (show 1 ≤ ∞ by simp)).exists_lipschitzOnWith
  let B := (L : ℝ) + ‖fderiv ℝ logRoot I‖ + 1
  have H : ∀ᶠ A in 𝓝 I, A ∈ s ∧ D A ≠ 0 ∧ ‖fderiv ℝ logRoot A‖ < B :=
    (eventually_mem_set.mpr hs).and ((hD.continuous.continuousAt.eventually_ne (by simp [hI])).and
      ((h.continuousAt_fderiv (by simp)).norm.eventually (gt_mem_nhds
        (by unfold B; linarith [L.coe_nonneg]))))
  obtain ⟨ε,he,hε⟩ := Metric.mem_nhds_iff.mp H
  refine ⟨B, min (ε/2) (1/2), by unfold B; positivity, by positivity, min_le_right .., ?_⟩
  intro A ha
  obtain ⟨ha',hd,hb⟩ := hε (show A ∈ Metric.ball I ε by
    rw [Metric.mem_ball, dist_eq_norm]; exact lt_of_le_of_lt (le_trans ha (min_le_left ..)) (by linarith))
  refine ⟨sm A hd,hb.le,?_⟩
  have e : logRoot I = 0 := by change log (D I) / 4 = 0; simp [hI]
  have hh := hl.norm_sub_le ha' (mem_of_mem_nhds hs)
  rw [e, sub_zero, Real.norm_eq_abs] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (by unfold B; linarith [norm_nonneg (fderiv ℝ logRoot I)]) (norm_nonneg _))

private def ent (x : ℝ) := x^2 * log (x^2) + 1

private lemma ent_cont : Continuous ent :=
  (continuous_mul_log.comp (continuous_id.pow 2)).add continuous_const

private lemma smooth {K : Set (Space n)} (hK : IsCompact K)
    {w : Space n → ℝ} (hw : ContDiff ℝ ∞ w) (hs : tsupport w ⊆ K)
    {m t : ℝ} (hm : (∫ x in K, w x ^ 2) = m) (hp : 0 < m) (ht : 0 < t) :
    (∫ x in K, ent (w x)) ≤
      4*t * (∫ x in K, ‖fderiv ℝ w x‖ ^ 2) + m * (log m - logFactor n t - n) +
        (∫ _ : Space n in K, (1:ℝ)) := by
  let c := (√m)⁻¹
  have hc : c^2 = m⁻¹ := by rw [show c = _ from rfl, inv_pow, sq_sqrt hp.le]
  let u := fun x => c * w x
  have hu : ContDiff ℝ ∞ u := contDiff_const.mul hw
  have su : tsupport u ⊆ K := (tsupport_mul_subset_right ..).trans hs
  have h0 (x) (hx : x ∉ K) : u x = 0 :=
    image_eq_zero_of_notMem_tsupport (mt (@su x) hx)
  have hn : (∫ x, u x ^ 2) = 1 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K)
      (fun x hx => by simp [h0 x hx])]
    simp only [u, mul_pow, hc, integral_const_mul, hm, inv_mul_cancel₀ hp.ne']
  have h := euclideanW n t ht u hu (hK.of_isClosed_subset (isClosed_tsupport _) su) hn
  unfold W at h
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K)
    (fun x hx => by simp [h0 x hx, fderiv_of_notMem_tsupport ℝ (mt (@su x) hx)])] at h
  have e : (fun x => 4*t * ‖fderiv ℝ u x‖^2 - u x ^ 2 * log (u x ^ 2)) =
      fun x => m⁻¹ * ((4*t * ‖fderiv ℝ w x‖^2 + log m * w x ^ 2 + 1) - ent (w x)) := by
    funext x
    have hd : fderiv ℝ u x = c • fderiv ℝ w x :=
      (((hw.differentiable (by simp)) x).hasFDerivAt.const_mul c).fderiv
    rw [hd,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,hc]
    simp only [ent,u,mul_pow,hc]
    by_cases hx : w x = 0
    · simp [hx]; ring
    rw [log_mul (inv_ne_zero hp.ne') (pow_ne_zero 2 hx), log_inv]
    ring
  have hi := ((hw.continuous_fderiv (by simp)).norm.pow 2).continuousOn.integrableOn_compact hK
    (μ := volume)
  have hj := (hw.continuous.pow 2).continuousOn.integrableOn_compact hK (μ := volume)
  have hk := (ent_cont.comp hw.continuous).continuousOn.integrableOn_compact hK (μ := volume)
  have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top (μ := volume)⟩
  have ha := (hi.integrable.const_mul (4*t)).add (hj.integrable.const_mul (log m))
  rw [e, integral_const_mul, integral_sub, integral_add, integral_add, integral_const_mul, integral_const_mul, hm] at h
  · field_simp at h; linarith
  · exact hi.integrable.const_mul _
  · exact hj.integrable.const_mul _
  · exact ha
  · exact integrable_const _
  · exact ha.add (integrable_const _)
  · exact hk

private lemma squared {X E : Type} [MeasurableSpace X] [NormedAddCommGroup E]
    {μ : Measure X} {f : ℕ → X → E} {g : X → E} {b : X → ℝ}
    (hi : ∀ i, AEStronglyMeasurable (f i) μ)
    (hb : Integrable b μ) (ht : ∀ᵐ x ∂μ, Tendsto (fun i => f i x) atTop (𝓝 (g x)) ∧
      ∀ i, ‖f i x‖ ^ 2 ≤ b x) :
    Integrable (fun x => ‖g x‖ ^ 2) μ ∧ Tendsto (fun i => ∫ x, ‖f i x‖ ^ 2 ∂μ)
      atTop (𝓝 (∫ x, ‖g x‖^2 ∂μ)) := by
  constructor
  · refine hb.mono' ((aestronglyMeasurable_of_tendsto_ae _ hi
      (ht.mono fun _ h => h.1)).norm.pow 2) ?_
    filter_upwards [ht] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact le_of_tendsto (hx.1.norm.pow 2) (Eventually.of_forall hx.2)
  apply tendsto_integral_of_dominated_convergence b (fun i => (hi i).norm.pow 2) hb
  · intro i
    filter_upwards [ht] with x hx
    rw [Pi.pow_apply, Real.norm_of_nonneg (sq_nonneg _)]; exact hx.2 i
  exact ht.mono fun _ h => h.1.norm.pow 2

private lemma sq_limit {E : Type} [NormedAddCommGroup E] {u : ℕ → E} {p : E}
    {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 0)) (h : ∀ i, ‖u i - p‖^2 ≤ f i) :
    Tendsto u atTop (𝓝 p) ∧ ∀ i, ‖u i‖^2 ≤ 2 * (f i + ‖p‖^2) := by
  constructor
  · apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have e := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hf
      (fun i => sq_nonneg ‖u i - p‖) h
    simpa using e.sqrt
  intro i
  have e := norm_add_le (u i - p) p
  rw [sub_add_cancel] at e
  nlinarith [sq_nonneg (‖u i - p‖ - ‖p‖), h i, norm_nonneg (u i)]

private lemma approx {K : Set (Space n)} (hK : IsCompact K)
    {z : Space n → ℝ} {p : Space n → Space n →L[ℝ] ℝ} (hz : CompactH1 K z p) :
    ∃ (u : ℕ → Space n → ℝ) (b : Space n → ℝ),
    (∀ i, ContDiff ℝ ∞ (u i) ∧ tsupport (u i) ⊆ K) ∧ IntegrableOn b K ∧
    ∀ᵐ x ∂volume.restrict K,
      Tendsto (fun i => u i x) atTop (𝓝 (z x)) ∧
      Tendsto (fun i => fderiv ℝ (u i) x) atTop (𝓝 (p x)) ∧
      ∀ i, (u i x)^2 + ‖fderiv ℝ (u i) x‖^2 ≤ b x := by
  obtain ⟨hz,hp,_,u,hu,hs⟩ := hz
  let f := fun i x => (u i x - z x)^2 + ‖fderiv ℝ (u i) x - p x‖^2
  have hi (i) : Integrable (f i) (volume.restrict K) := by
    have hc : HasCompactSupport (u i) := hK.of_isClosed_subset (isClosed_tsupport _) (hu i).2
    have a := ((hu i).1.continuous.memLp_of_hasCompactSupport hc).sub hz
    have b := (((hu i).1.continuous_fderiv (by simp)).memLp_of_hasCompactSupport
      (hc.fderiv ℝ)).sub hp
    exact (((memLp_two_iff_integrable_sq a.aestronglyMeasurable).mp a).add
      ((memLp_two_iff_integrable_sq_norm b.aestronglyMeasurable).mp b)).restrict
  obtain ⟨b,hb,ht⟩ := envelope hi (by intros; unfold f; positivity) hs
  have ib := ((hb.add ((memLp_two_iff_integrable_sq hz.aestronglyMeasurable).mp hz).restrict).const_mul 2).add
    ((hb.add ((memLp_two_iff_integrable_sq_norm hp.aestronglyMeasurable).mp hp).restrict).const_mul 2)
  refine ⟨u,_,hu,ib,?_⟩
  filter_upwards [ht] with x hx
  obtain ⟨a,ha⟩ := sq_limit (u := fun i => u i x) (p := z x) hx.1
    (by intro i; rw [Real.norm_eq_abs,sq_abs]; exact le_add_of_nonneg_right (sq_nonneg _))
  obtain ⟨d,hd⟩ := sq_limit (u := fun i => fderiv ℝ (u i) x) (p := p x) hx.1
    (fun i => le_add_of_nonneg_left (sq_nonneg _))
  refine ⟨a,d,fun i => ?_⟩
  simp only [Real.norm_eq_abs,sq_abs] at ha
  simp only [Pi.add_apply]
  linarith [ha i,hd i,hx.2 i]

private lemma extensionW {K : Set (Space n)} (hK : IsCompact K)
    {w : ℕ → Space n → ℝ} (hw : ∀ i, ContDiff ℝ ∞ (w i) ∧ tsupport (w i) ⊆ K)
    {z : Space n → ℝ} {p : Space n → Space n →L[ℝ] ℝ} {b : Space n → ℝ}
    (hb : IntegrableOn b K)
    (hap : ∀ᵐ x ∂volume.restrict K, Tendsto (fun i => w i x) atTop (𝓝 (z x)) ∧
      Tendsto (fun i => fderiv ℝ (w i) x) atTop (𝓝 (p x)) ∧
      ∀ i, w i x ^ 2 + ‖fderiv ℝ (w i) x‖^2 ≤ b x)
    (hm : (∫ x in K, z x ^ 2) = 1) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun x => ‖p x‖^2) K ∧ IntegrableOn (fun x => ent (z x)) K ∧
    (∫ x in K, ent (z x)) ≤ 4*t * (∫ x in K, ‖p x‖^2) - logFactor n t - n +
        (∫ _ : Space n in K, (1:ℝ)) := by
  obtain ⟨_,a⟩ := squared (g := z) (fun i => (hw i).1.continuous.aestronglyMeasurable)
    hb (hap.mono fun x h => ⟨h.1,fun i => by
      rw [Real.norm_eq_abs,sq_abs]; exact (le_add_of_nonneg_right (sq_nonneg _)).trans (h.2.2 i)⟩)
  simp only [Real.norm_eq_abs,sq_abs,hm] at a
  obtain ⟨hi,d⟩ := squared (g := p)
    (fun i => ((hw i).1.continuous_fderiv (by simp)).aestronglyMeasurable)
    hb (hap.mono fun x h => ⟨h.2.1,fun i =>
      (le_add_of_nonneg_left (sq_nonneg _)).trans (h.2.2 i)⟩)
  have hlim := ((d.const_mul (4*t)).add
    (a.mul (((a.log one_ne_zero).sub_const (logFactor n t)).sub_const (n:ℝ)))).add_const
    (∫ _ : Space n in K, (1:ℝ))
  have e := fatou (f := fun i x => ent (w i x)) (g := fun x => ent (z x))
    (fun i => (ent_cont.comp (hw i).1.continuous).continuousOn.integrableOn_compact hK)
    (fun i x => by unfold ent; linarith [self_sub_one_le_mul_log (sq_nonneg (w i x)),sq_nonneg (w i x)])
    (hap.mono fun x h => ent_cont.continuousAt.tendsto.comp h.1)
    ((a.eventually (lt_mem_nhds zero_lt_one)).mono fun i h => smooth hK (hw i).1 (hw i).2 rfl h ht) hlim
  exact ⟨hi,e.1,by simpa [sub_eq_add_neg,add_assoc] using e.2⟩

private def jet (l z : ℝ) (d p : Space n →L[ℝ] ℝ) :=
  exp l • p + z • (exp l • d)

private lemma jet_bound {l z B : ℝ} {d p : Space n →L[ℝ] ℝ}
    (hl : exp l ≤ B) (hd : ‖d‖ ≤ B) :
    (exp l * z)^2 + ‖jet l z d p‖^2 ≤
      (3*B^2 + 2*B^4) * (z^2 + ‖p‖^2) := by
  have hb := (exp_pos l).le.trans hl
  have e : ‖jet l z d p‖ ≤ B * ‖p‖ + |z| * (B * B) := by
    apply (norm_add_le ..).trans
    simp only [norm_smul,Real.norm_eq_abs,abs_of_pos (exp_pos l)]
    gcongr
  have h := pow_le_pow_left₀ (norm_nonneg _) e 2
  have hh := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (exp_pos l).le hl 2) (sq_nonneg z)
  have hh' := sq_nonneg (B * ‖p‖ - |z| * (B * B))
  rw [mul_pow]
  nlinarith only [h,hh,hh',congrArg (fun a => a * B^4) (sq_abs z),
    sq_nonneg (B * ‖p‖),sq_nonneg (B*z),sq_nonneg (B^2 * ‖p‖)]

private lemma weighted {K : Set (Space n)} (hK : IsCompact K)
    {z : Space n → ℝ} {p : Space n → Space n →L[ℝ] ℝ} (hz : CompactH1 K z p)
    {l : Space n → ℝ} (hl : ∀ x ∈ K, ContDiffAt ℝ ∞ l x)
    (hm : (∫ x in K, (exp (l x) * z x)^2) = 1) {t : ℝ} (ht : 0 < t) :
    let w := fun x => exp (l x) * z x
    let q := fun x => jet (l x) (z x) (fderiv ℝ l x) (p x)
    IntegrableOn (fun x => ‖q x‖^2) K ∧ IntegrableOn (fun x => ent (w x)) K ∧
    (∫ x in K, ent (w x)) ≤ 4*t * (∫ x in K, ‖q x‖^2) - logFactor n t - n +
        (∫ _ : Space n in K, (1:ℝ)) := by
  obtain ⟨u,b,hu,hb,ha⟩ := approx hK hz
  let w := fun i x => exp (l x) * u i x
  have hs (i) : tsupport (w i) ⊆ K := (tsupport_mul_subset_right ..).trans (hu i).2
  have hw (i) : ContDiff ℝ ∞ (w i) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ K
    · exact (hl x hx).exp.mul (hu i).1.contDiffAt
    exact contDiffAt_const.congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp (mt (@hs i x) hx))
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn
    (f := fun x => exp (l x) + ‖fderiv ℝ l x‖)
    (fun x hx => (((hl x hx).exp.continuousAt).add
      ((hl x hx).continuousAt_fderiv (by simp)).norm).continuousWithinAt)
  refine extensionW hK (fun i => ⟨hw i,hs i⟩)
    (hb.integrable.const_mul (3*B^2 + 2*B^4)) ?_ hm ht
  filter_upwards [ha,ae_restrict_mem hK.measurableSet] with x hx h
  have e (i) : fderiv ℝ (w i) x = jet (l x) (u i x) (fderiv ℝ l x) (fderiv ℝ (u i) x) :=
    (((hl x h).differentiableAt (by simp)).hasFDerivAt.exp.mul
      (((hu i).1.differentiable (by simp) x).hasFDerivAt)).fderiv
  simp only [e]
  have he := (le_abs_self _).trans (hB x h)
  refine ⟨hx.1.const_mul _,(tendsto_const_nhds.smul hx.2.1).add
    (hx.1.smul tendsto_const_nhds),fun i => ?_⟩
  exact (jet_bound (by linarith [norm_nonneg (fderiv ℝ l x)]) (by linarith [exp_pos (l x)])).trans
    (mul_le_mul_of_nonneg_left (hx.2.2 i) (by positivity))

private lemma kinetic {η B l z : ℝ} (he : 0 ≤ η) (hs : η ≤ 1/2)
    {A : MetricOp n} (ha : ‖A - ContinuousLinearMap.id ℝ (Space n)‖ ≤ η)
    (v : Space n) {d : Space n →L[ℝ] ℝ} (hd : ‖d‖ ≤ B * η) :
    ‖jet l z d (innerSL ℝ (A v))‖^2 ≤
      (1+12*η) * (exp l ^ 2 * ⟪A v,v⟫_ℝ) + 2*B^2*η * (exp l * z)^2 := by
  have h : ‖A v - v‖ ≤ η * ‖v‖ :=
    ((A - ContinuousLinearMap.id ℝ (Space n)).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
  have h1 : ‖A v‖ ≤ (1+η) * ‖v‖ := by linarith [norm_sub_norm_le (A v) v]
  have h2 : (1-η) * ‖v‖^2 ≤ ⟪A v,v⟫_ℝ := by
    have e := (neg_le_abs _).trans (abs_real_inner_le_norm (A v - v) v)
    rw [inner_sub_left,real_inner_self_eq_norm_sq] at e
    nlinarith [mul_le_mul_of_nonneg_right h (norm_nonneg v)]
  have e1 : (1+η)^3 ≤ (1+12*η)*(1-η) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hs) (sq_nonneg η),mul_nonneg he (sub_nonneg.mpr hs)]
  have e2 : (1+η)*‖A v‖^2 ≤ (1+12*η)*⟪A v,v⟫_ℝ := by
    calc
      _ ≤ (1+η)*((1+η)*‖v‖)^2 := by gcongr
      _ = (1+η)^3*‖v‖^2 := by ring
      _ ≤ (1+12*η)*(1-η)*‖v‖^2 := by gcongr
      _ ≤ _ := by rw [mul_assoc]; gcongr
  have e3 : ‖jet l z d (innerSL ℝ (A v))‖ ≤ exp l * (‖A v‖ + |z| * (B*η)) := by
    apply (norm_add_le ..).trans
    rw [norm_smul,norm_smul,norm_smul,innerSL_apply_norm,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_pos (exp_pos _)]
    nlinarith only [mul_le_mul_of_nonneg_left hd (mul_nonneg (abs_nonneg z) (exp_pos l).le)]
  have e4 : (‖A v‖ + |z| * (B*η))^2 ≤ (1+12*η)*⟪A v,v⟫_ℝ + 2*B^2*η*z^2 := by
    nlinarith only [e2, mul_nonneg he (sq_nonneg (‖A v‖ - |z| * B)),
      mul_nonneg (mul_nonneg he (show 0 ≤ 1-η by linarith)) (sq_nonneg (|z| * B)),
      congrArg (fun a => 2*B^2*η*a) (sq_abs z)]
  apply (pow_le_pow_left₀ (norm_nonneg _) e3 2).trans
  rw [mul_pow]
  convert mul_le_mul_of_nonneg_left e4 (sq_nonneg (exp l)) using 1
  ring

private lemma times {τ η : ℝ} (ht : 0 < τ) (he : 0 ≤ η) (n : ℕ) :
    logFactor n τ - logFactor n (τ / (1 + 12*η)) ≤ 6*n*η := by
  unfold logFactor
  rw [← mul_div_assoc,log_div (by positivity) (by positivity)]
  have h := log_le_sub_one_of_pos (show 0 < 1+12*η by positivity)
  nlinarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) n)]


private lemma ent_change (l z : ℝ) :
    ent (exp l * z) = exp l ^ 2 * (z^2 * log (z^2)) + 2*l*(exp l * z)^2 + 1 := by
  by_cases h : z = 0
  · simp [ent,h]
  unfold ent
  rw [mul_pow, log_mul (by positivity) (pow_ne_zero 2 h),log_pow,log_exp]
  ring

private lemma mul_cont {K : Set (Space n)} (hK : IsCompact K)
    {f g : Space n → ℝ} (hc : ContinuousOn f K) (hi : IntegrableOn g K) :
    IntegrableOn (fun x => f x * g x) K := by
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hc
  exact hi.integrable.bdd_mul (hc.aestronglyMeasurable hK.measurableSet)
    ((ae_restrict_mem hK.measurableSet).mono hB)

private lemma pairing {p : Space n → Space n →L[ℝ] ℝ} {v : Space n → Space n}
    (hp : MemLp p 2 volume) (hv : MemLp v 2 volume) :
    Integrable (fun x => p x (v x)) := by
  have hc : Continuous (fun a : (Space n →L[ℝ] ℝ) × Space n => a.1 a.2) := by fun_prop
  exact (hp.norm.integrable_mul hv.norm).mono'
    (hc.comp_aestronglyMeasurable (hp.aestronglyMeasurable.prodMk hv.aestronglyMeasurable))
    (ae_of_all _ fun x => (p x).le_opNorm _)

private lemma compare {K : Set (Space n)} (hK : IsCompact K)
    {g : Space n → MetricOp n} {R z l : Space n → ℝ}
    {p : Space n → Space n →L[ℝ] ℝ} {v : Space n → Space n}
    (hr : ContinuousOn R K) (hl : ContinuousOn l K)
    (hp : MemLp p 2 volume) (hv : MemLp v 2 volume)
    (heq : ∀ᵐ x ∂volume.restrict K, p x = innerSL ℝ (g x (v x)))
    (hm : (∫ x in K, (exp (l x) * z x)^2) = 1)
    {η B τ t : ℝ} (he : 0 ≤ η) (hs : η ≤ 1/2) (ht : 0 < t)
    (ht' : t ≤ 1) (hτ : t*(1+12*η) = τ) (hτ' : τ ≤ 1)
    (hnear : ∀ x ∈ K, ‖g x - ContinuousLinearMap.id ℝ (Space n)‖ ≤ η ∧
      -η ≤ R x ∧ |l x| ≤ B*η ∧ ‖fderiv ℝ l x‖ ≤ B*η)
    (hi : IntegrableOn (fun x => ‖jet (l x) (z x) (fderiv ℝ l x) (p x)‖^2) K)
    (hj : IntegrableOn (fun x => ent (exp (l x) * z x)) K) :
    4*t * (∫ x in K, ‖jet (l x) (z x) (fderiv ℝ l x) (p x)‖^2) -
    (∫ x in K, ent (exp (l x) * z x)) + (∫ _ : Space n in K, (1:ℝ)) -
      (8*B^2 + 1 + 2*B)*η ≤
    ∫ x in K, exp (l x)^2 *
      (4*τ*⟪g x (v x),v x⟫_ℝ + τ*R x*z x^2 - z x^2*log (z x^2)) := by
  have h1 : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top (μ := volume)⟩
  have im : IntegrableOn (fun x => (exp (l x)*z x)^2) K :=
    Integrable.of_integral_ne_zero (by rw [hm]; norm_num)
  have ia := mul_cont hK ((continuousOn_const (c := 4*τ)).mul ((continuous_exp.comp_continuousOn hl).pow 2)) (pairing hp hv).integrableOn
  have ib := mul_cont hK ((continuousOn_const (c := τ)).mul hr |>.add
    ((continuousOn_const (c := 2)).mul hl)) im
  have ic := ((ia.integrable.add ib.integrable).sub hj.integrable).add (integrable_const (1:ℝ))
  have eq : (∫ x in K, exp (l x)^2 *
      (4*τ*⟪g x (v x),v x⟫_ℝ + τ*R x*z x^2 - z x^2*log (z x^2))) =
      ∫ x in K, (4*τ*exp (l x)^2)*(p x (v x)) +
        (τ*R x + 2*l x)*(exp (l x)*z x)^2 - ent (exp (l x)*z x) + 1 := by
    apply integral_congr_ae
    filter_upwards [heq] with x hx
    rw [hx,innerSL_apply_apply,ent_change]
    ring
  rw [eq,← integral_const_mul,← integral_sub (hi.integrable.const_mul _) hj,
    ← integral_add _ (integrable_const _),← show ((8*B^2 + 1 + 2*B)*η) * (∫ x in K, (exp (l x)*z x)^2) = (8*B^2 + 1 + 2*B)*η by rw [hm,mul_one],
    ← integral_const_mul,← integral_sub]
  · refine integral_mono_ae ?_ ic ?_
    · exact (((hi.integrable.const_mul _).sub hj.integrable).add (integrable_const _)).sub (im.integrable.const_mul _)
    filter_upwards [heq,ae_restrict_mem hK.measurableSet] with x hx hx'
    obtain ⟨hg,hR,hl',hd⟩ := hnear x hx'
    rw [hx,innerSL_apply_apply]
    have a := mul_le_mul_of_nonneg_left (kinetic (l := l x) (z := z x) he hs hg (v x) hd) (show 0 ≤ 4*t by positivity)
    have b : -η - 2*B*η ≤ τ*R x + 2*l x := by
      have hτ0 : 0 ≤ τ := by rw [← hτ]; positivity
      nlinarith [abs_le.mp hl' |>.1, mul_le_mul_of_nonneg_left hR hτ0]
    have c := mul_le_mul_of_nonneg_right b (sq_nonneg (exp (l x)*z x))
    have d := mul_le_mul_of_nonneg_right ht' (show 0 ≤ 8*B^2*η*(exp (l x)*z x)^2 by positivity)
    rw [← hτ] at c ⊢
    linarith only [a,c,d]
  all_goals first
    | exact ((hi.integrable.const_mul _).sub hj.integrable).add (integrable_const _)
    | exact im.integrable.const_mul _
    | exact (hi.integrable.const_mul _).sub hj.integrable

theorem entropy_lower_bound : lowerBound := by
  intro n
  obtain ⟨B,ε,hB,hε,hsmall,hD⟩ := local_bounds n
  refine ⟨8*B^2 + 1 + 2*B + 6*n,ε,by positivity,hε,?_⟩
  intro η he he' a r K hK hsub g R hg hr hnear z p v hz hv heq hm τ ht ht'
  let l := fun x => logRoot (g x)
  have cg (x) (hx : x ∈ K) := hg.contDiffAt (Metric.isOpen_ball.mem_nhds (hsub hx))
  have hl (x) (hx : x ∈ K) : ContDiffAt ℝ ∞ l x :=
    (hD (g x) ((hnear x (hsub hx)).1.trans he')).1.comp x (cg x hx)
  have hn : ∀ x ∈ K, ‖g x - ContinuousLinearMap.id ℝ (Space n)‖ ≤ η ∧
      -η ≤ R x ∧ |l x| ≤ B*η ∧ ‖fderiv ℝ l x‖ ≤ B*η := by
    intro x hx
    obtain ⟨ha,hb,hc⟩ := hnear x (hsub hx)
    obtain ⟨hd,hd',hd''⟩ := hD (g x) (ha.trans he')
    refine ⟨ha,hc,hd''.trans (mul_le_mul_of_nonneg_left ha hB.le),?_⟩
    have e := ((hd.differentiableAt (by simp)).hasFDerivAt.comp x
      ((cg x hx).differentiableAt (by simp)).hasFDerivAt).fderiv
    change ‖fderiv ℝ (logRoot ∘ g) x‖ ≤ _
    rw [e]
    exact (ContinuousLinearMap.opNorm_comp_le ..).trans (mul_le_mul hd' hb (norm_nonneg _) hB.le)
  let t := τ / (1+12*η)
  have tp : 0 < t := by unfold t; positivity
  have ts : t ≤ 1 := (div_le_self ht.le (by linarith)).trans ht'
  have te : t*(1+12*η) = τ := div_mul_cancel₀ _ (by positivity)
  obtain ⟨hi,hj,hw⟩ := weighted hK hz hl hm tp
  have h := compare hK (hr.mono hsub) (fun x hx => (hl x hx).continuousAt.continuousWithinAt)
    hz.2.1 hv heq hm he (he'.trans hsmall) tp ts te ht' hn hi hj
  have htime : logFactor n τ - logFactor n t ≤ 6*n*η := times ht he n
  unfold chartW
  dsimp only [l] at h hw
  linarith only [h,hw,htime]

open Metric Set MeasureTheory.Measure
open scoped Convolution NNReal

private lemma lipWeak {K : Set (Space n)} (hK : IsCompact K)
    {z : Space n → ℝ} (hs : tsupport z ⊆ K) {L : ℝ≥0} (hl : LipschitzWith L z) :
    WeakH1 K z (fderiv ℝ z) := by
  have hc : HasCompactSupport z := hK.of_isClosed_subset (isClosed_tsupport _) hs
  have hz (x) (hx : x ∉ K) : z x = 0 ∧ fderiv ℝ z x = 0 :=
    ⟨image_eq_zero_of_notMem_tsupport (mt (@hs x) hx),
      fderiv_of_notMem_tsupport ℝ (mt (@hs x) hx)⟩
  refine ⟨hl.continuous.memLp_of_hasCompactSupport hc, ?_, ae_of_all _ hz, ?_⟩
  · have : IsFiniteMeasure (volume.restrict K) :=
      ⟨by simpa using hK.measure_lt_top (μ := volume)⟩
    have h : MemLp (fderiv ℝ z) 2 (volume.restrict K) :=
      MemLp.of_bound (measurable_fderiv ℝ z).aestronglyMeasurable L
        (ae_of_all _ fun _ => norm_fderiv_le_of_lipschitz ℝ hl)
    apply ((memLp_indicator_iff_restrict hK.measurableSet.nullMeasurableSet).mpr h).ae_eq
    filter_upwards with x
    by_cases hx : x ∈ K
    · simp [hx]
    · simp [hx,(hz x hx).2]
  · intro φ hφ hcφ d
    obtain ⟨D,hD⟩ := hφ.lipschitzWith_of_hasCompactSupport hcφ (by simp)
    refine Eq.trans ?_ ((hl.integral_lineDeriv_mul_eq (μ := volume) hD hcφ d).trans ?_)
    · apply integral_congr_ae
      filter_upwards [hl.ae_differentiableAt_of_real (μ := volume)] with x hx
      rw [hx.lineDeriv_eq_fderiv]
    · rw [← integral_neg]
      apply integral_congr_ae
      filter_upwards with x
      rw [(hφ.differentiable (by simp) x).lineDeriv_eq_fderiv,map_neg,neg_mul]

theorem cutoff_weak : cutoffWeak := by
  intro n a r K hK hs f u hf hL hu
  obtain ⟨L,hl⟩ := hL
  obtain ⟨δ,hd,ht⟩ := hK.exists_cthickening_subset_open isOpen_ball hs
  have hc : IsCompact (cthickening δ K) := hK.cthickening
  obtain ⟨M,hm⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hc
    (((hu.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).locallyLipschitzOn
      (convex_ball a r)).mono ht)
  obtain ⟨A,hA⟩ := hc.exists_bound_of_continuousOn (hl.continuousOn.mono ht)
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn (hu.continuousOn.mono ht)
  let C := max (|A| * M + L * |B|) (|A| * |B| / δ)
  have cp : 0 ≤ C := le_trans (by positivity) (le_max_right _ _)
  have hz (x) (hx : x ∉ K) : (f * u) x = 0 := by
    simp [image_eq_zero_of_notMem_tsupport (mt (@hf x) hx)]
  have one (x y) (hx : x ∈ K) : dist ((f*u) x) ((f*u) y) ≤ C * dist x y := by
    have hx' := self_subset_cthickening (δ := δ) K hx
    have fa := (hA x hx').trans (le_abs_self _)
    by_cases hy : y ∈ cthickening δ K
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
      rw [dist_eq_norm, Pi.mul_apply, Pi.mul_apply,
        show f x * u x - f y * u y = f x * (u x - u y) + (f x - f y) * u y by ring]
      refine (norm_add_le ..).trans ?_
      rw [norm_mul,norm_mul,add_mul,mul_assoc,mul_right_comm (L : ℝ)]
      exact add_le_add (mul_le_mul fa (hm.norm_sub_le hx' hy) (by positivity) (by positivity))
        (mul_le_mul (hl.norm_sub_le (ht hx') (ht hy)) ((hB y hy).trans (le_abs_self _))
          (by positivity) (by positivity))
    · have h : δ ≤ dist x y := le_of_not_ge fun h =>
        hy (mem_cthickening_of_dist_le y x δ K hx (dist_comm x y ▸ h))
      rw [hz y (fun h => hy (self_subset_cthickening _ h)), dist_zero_right, Pi.mul_apply,norm_mul]
      refine (mul_le_mul fa ((hB x hx').trans (le_abs_self _)) (by positivity) (by positivity)).trans ?_
      exact (div_le_iff₀ hd |>.mp (le_max_right _ _ : _ ≤ C)).trans
        (mul_le_mul_of_nonneg_left h cp)
  apply lipWeak hK (tsupport_mul_subset_left.trans hf) (L := ⟨C,cp⟩)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change dist ((f*u) x) ((f*u) y) ≤ C * dist x y
  by_cases hx : x ∈ K
  · exact one x y hx
  by_cases hy : y ∈ K
  · rw [dist_comm,dist_comm x y]; exact one y x hy
  rw [hz x hx,hz y hy,dist_self]
  exact mul_nonneg cp dist_nonneg

section Smoothing
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {f : Space n → E}

omit [NormedSpace ℝ E] [CompleteSpace E] in
private lemma translation (hf : MemLp f 2 volume) :
    Continuous (fun y => ∫ x, ‖f (x-y) - f x‖^2) := by
  let v := hf.toLp f
  let T := fun y => Lp.compMeasurePreserving (fun x => x - y)
    (measurePreserving_sub_right volume y) v
  have hc : Continuous T := by
    let S : C(Space n, C(Space n, Space n)) :=
      (⟨fun z : Space n × Space n => z.2 - z.1, continuous_snd.sub continuous_fst⟩ :
        C(Space n × Space n, Space n)).curry
    exact continuous_const.compMeasurePreservingLp S.continuous
      (fun y => measurePreserving_sub_right volume y) (by norm_num)
  refine ((hc.sub (continuous_const (y := v))).norm.pow 2 : Continuous
    (fun y => ‖T y - v‖^2)).congr ?_
  intro y
  have h : ⇑(T y - v) =ᵐ[volume] fun x => f (x-y) - f x := by
    refine (Lp.coeFn_sub _ _).trans (EventuallyEq.sub ?_ hf.coeFn_toLp)
    exact (Lp.coeFn_compMeasurePreserving _ _).trans
      ((measurePreserving_sub_right volume y).quasiMeasurePreserving.ae_eq_comp hf.coeFn_toLp)
  have hm := ((Lp.memLp (T y - v)).ae_eq h)
  change ‖T y - v‖^2 = _
  rw [Lp.norm_def,eLpNorm_congr_ae h,hm.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  norm_num [← Real.sqrt_eq_rpow]
  exact Real.sq_sqrt (integral_nonneg fun x => sq_nonneg _)

omit [CompleteSpace E] in
private lemma avg_bound {k : Space n → ℝ} {F : Space n → E}
    (hk : ∀ y, 0 ≤ k y) (hi : Integrable k) (ho : (∫ y, k y) = 1)
    (ha : Integrable (fun y => k y • F y))
    (hb : Integrable (fun y => k y * ‖F y‖^2)) :
    ‖∫ y, k y • F y‖^2 ≤ ∫ y, k y * ‖F y‖^2 := by
  let a := ‖∫ y, k y • F y‖
  have ha' : 0 ≤ a := norm_nonneg _
  have h := integral_mono (ha.norm.const_mul (2*a)) (hb.add (hi.mul_const (a^2)))
    (by
      intro y
      simp only [Pi.add_apply,norm_smul,Real.norm_of_nonneg (hk y)]
      nlinarith [mul_nonneg (hk y) (sq_nonneg (‖F y‖ - a))])
  simp only [Pi.add_apply] at h
  rw [integral_const_mul,integral_add hb (hi.mul_const _),integral_mul_const,ho] at h
  change a^2 ≤ _
  have h' : a ≤ ∫ y, ‖k y • F y‖ := norm_integral_le_integral_norm _
  nlinarith


private lemma smooth_error (hf : MemLp f 2 volume) (S : Set (Space n))
    (b : ContDiffBump (0 : Space n)) {ε : ℝ}
    (hs : ∀ y ∈ ball (0 : Space n) b.rOut, (∫ x, ‖f (x-y) - f x‖^2) ≤ ε) :
    (∫ x in S, ‖(∫ y, b.normed volume (x-y) • f y) - f x‖^2) ≤ ε := by
  let k := b.normed volume
  have hk : Continuous k := b.continuous_normed
  have hc : HasCompactSupport k := b.hasCompactSupport_normed
  have hi := hk.integrable_of_hasCompactSupport hc (μ := volume)
  have ho : (∫ y, k y) = 1 := b.integral_normed
  let F := fun x y => k y * ‖f (x-y) - f x‖^2
  have hn (x y) : 0 ≤ F x y := mul_nonneg (b.nonneg_normed _) (sq_nonneg _)
  have hfi (y) : Integrable (fun x => F x y) := by
    have h := (hf.comp_measurePreserving (measurePreserving_sub_right volume y)).sub hf
    exact ((memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h).const_mul _
  have hprod : Integrable (Function.uncurry F) (volume.prod volume) := by
    have ha := hf.aestronglyMeasurable
    have hm : AEStronglyMeasurable (Function.uncurry F) (volume.prod volume) :=
      (hk.comp continuous_snd).aestronglyMeasurable.mul
        (((ha.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub volume volume)).sub
          (ha.comp_quasiMeasurePreserving quasiMeasurePreserving_fst)).norm.pow 2)
    apply (integrable_prod_iff' hm).mpr
    refine ⟨ae_of_all _ hfi, ?_⟩
    simp only [Function.uncurry, Real.norm_of_nonneg (hn _ _)]
    unfold F
    simp_rw [integral_const_mul]
    exact (hk.mul (translation hf)).integrable_of_hasCompactSupport hc.mul_right
  refine le_trans (integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _)
    hprod.integral_prod_left.restrict ?_) ?_
  · apply ae_restrict_of_ae
    filter_upwards [hprod.prod_right_ae] with x hx
    have hh : Integrable (fun y => k y • f (x-y)) :=
      ((hf.comp_measurePreserving (measurePreserving_sub_left volume x)).locallyIntegrable
        (by norm_num)).integrable_smul_left_of_hasCompactSupport hk hc
    change ‖(∫ y, k (x-y) • f y) - f x‖^2 ≤ ∫ y, F x y
    rw [← integral_sub_left_eq_self (fun y => k (x-y) • f y) volume x]
    simp only [sub_sub_cancel]
    have he : (∫ y, k y • (f (x-y) - f x)) = (∫ y, k y • f (x-y)) - f x := by
      simp_rw [smul_sub]
      rw [integral_sub hh (hi.smul_const _),integral_smul_const,ho,one_smul]
    rw [← he]
    apply avg_bound (fun y => b.nonneg_normed y) hi ho _ hx
    simp_rw [smul_sub]
    exact hh.sub (hi.smul_const _)
  · refine (setIntegral_le_integral hprod.integral_prod_left
      (ae_of_all _ fun x => integral_nonneg (hn x))).trans ?_
    change (∫ x, ∫ y, F x y) ≤ ε
    rw [integral_integral_swap hprod]
    have h := integral_mono hprod.integral_prod_right (hi.mul_const ε) (by
      intro y
      change (∫ x, k y * ‖f (x-y) - f x‖^2) ≤ k y * ε
      rw [integral_const_mul]
      by_cases hy : k y = 0
      · simp [hy]
      exact mul_le_mul_of_nonneg_left (hs y (b.support_normed_eq (μ := volume) ▸
        (show y ∈ Function.support (b.normed volume) from hy))) (b.nonneg_normed _))
    rw [integral_mul_const,ho,one_mul] at h
    exact h
end Smoothing

private def moll (k z : Space n → ℝ) := z ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] k

private lemma moll_deriv {K : Set (Space n)} {z : Space n → ℝ}
    {p : Space n → Space n →L[ℝ] ℝ} (hz : WeakH1 K z p)
    {k : Space n → ℝ} (hk : ContDiff ℝ ∞ k) (hc : HasCompactSupport k) (x : Space n) :
    fderiv ℝ (moll k z) x = ∫ y, k (x-y) • p y := by
  have hi := hz.1.locallyIntegrable (by norm_num)
  have hj := hz.2.1.locallyIntegrable (by norm_num)
  let L := ContinuousLinearMap.mul ℝ ℝ
  have hd := hc.hasFDerivAt_convolution_right L hi (hk.of_le (by simp)) x
  have h1 := (hc.fderiv ℝ).convolutionExists_right
    (ContinuousLinearMap.precompR (Space n) L) hi (hk.continuous_fderiv (by simp)) x
  have ht : HasCompactSupport (fun y => k (x-y)) := hc.comp_homeomorph (Homeomorph.subLeft x)
  have hs : ContDiff ℝ ∞ (fun y => k (x-y)) := hk.comp (contDiff_const.sub contDiff_id)
  have h2 := hj.integrable_smul_left_of_hasCompactSupport hs.continuous ht
  ext d
  change fderiv ℝ (z ⋆[L, volume] k) x d = _
  rw [hd.fderiv,convolution_def,ContinuousLinearMap.integral_apply h1,
    ContinuousLinearMap.integral_apply h2]
  refine Eq.trans ?_ ((hz.2.2.2 _ hs ht d).symm.trans ?_)
  · rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards with y
    have e := ((hk.differentiable (by simp) (x-y)).hasFDerivAt.comp y
      ((hasFDerivAt_id (𝕜 := ℝ) y).const_sub x)).fderiv
    change z y * fderiv ℝ k (x-y) d =
      -(fderiv ℝ (k ∘ HSub.hSub x) y d * z y)
    rw [e]
    simp [mul_comm]
  · apply integral_congr_ae
    filter_upwards with y
    simp [mul_comm]

private lemma graph {K : Set (Space n)} (hK : IsCompact K)
    {z : Space n → ℝ} {p : Space n → Space n →L[ℝ] ℝ}
    (hz : WeakH1 K z p) {δ : ℝ} (hd : 0 < δ) :
    CompactH1 (cthickening δ K) z p := by
  let S := cthickening δ K
  have hc : IsCompact S := hK.cthickening
  refine ⟨hz.1,hz.2.1,hz.2.2.1.mono fun x hx h => hx (fun h' =>
    h (self_subset_cthickening _ h')),?_⟩
  have step (ε : ℝ) (he : 0 < ε) : ∃ u : Space n → ℝ, (ContDiff ℝ ∞ u ∧ tsupport u ⊆ S) ∧
      (∫ x in S, (u x - z x)^2 + ‖fderiv ℝ u x - p x‖^2) ≤ ε := by
    have h0 : ∀ᶠ y in 𝓝 (0 : Space n), y ∈ ball 0 δ ∧
        (∫ x, ‖z (x-y) - z x‖^2) < ε/2 ∧ (∫ x, ‖p (x-y) - p x‖^2) < ε/2 :=
      (show ∀ᶠ y in 𝓝 (0 : Space n), y ∈ ball 0 δ from ball_mem_nhds _ hd).and
        (((translation hz.1).continuousAt.eventually (gt_mem_nhds
          (by simpa using half_pos he))).and
        ((translation hz.2.1).continuousAt.eventually (gt_mem_nhds
          (by simpa using half_pos he))))
    obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff.mp h0
    let b : ContDiffBump (0 : Space n) := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
    let k := b.normed volume
    let u := moll k z
    have hk : ContDiff ℝ ∞ k := b.contDiff_normed
    have hk' : HasCompactSupport k := b.hasCompactSupport_normed
    have hu : ContDiff ℝ ∞ u := hk'.contDiff_convolution_right
      (ContinuousLinearMap.mul ℝ ℝ) (hz.1.locallyIntegrable (by norm_num)) hk
    have hs : tsupport u ⊆ S := by
      apply closure_minimal _ hc.isClosed
      intro x hx
      by_contra h
      apply hx
      change (∫ y, z y * k (x-y)) = 0
      apply integral_eq_zero_of_ae
      filter_upwards [hz.2.2.1] with y hy
      by_cases hy' : y ∈ K
      · have e : k (x-y) = 0 := by
          by_contra he'
          have hm : x-y ∈ ball (0 : Space n) r := b.support_normed_eq (μ := volume) ▸
            (show x-y ∈ Function.support (b.normed volume) from he')
          have ht := (hball (mem_ball.mp hm)).1
          apply h
          exact mem_cthickening_of_dist_le x y δ K hy' (by
            simpa [dist_eq_norm] using (mem_ball.mp ht).le)
        simp [e]
      · simp [(hy hy').1]
    refine ⟨u,⟨hu,hs⟩,?_⟩
    have hcu : HasCompactSupport u := hc.of_isClosed_subset (isClosed_tsupport _) hs
    have a := (hu.continuous.memLp_of_hasCompactSupport hcu).sub hz.1
    have c := ((hu.continuous_fderiv (by simp)).memLp_of_hasCompactSupport (hcu.fderiv ℝ)).sub hz.2.1
    change (∫ x in S, ((u-z) x)^2 + ‖(fderiv ℝ u - p) x‖^2) ≤ ε
    rw [integral_add ((memLp_two_iff_integrable_sq a.aestronglyMeasurable).mp a).restrict
      ((memLp_two_iff_integrable_sq_norm c.aestronglyMeasurable).mp c).restrict]
    have e1 := smooth_error hz.1 S b (ε := ε/2) (fun y hy => (hball (mem_ball.mp hy)).2.1.le)
    have e2 := smooth_error hz.2.1 S b (ε := ε/2) (fun y hy => (hball (mem_ball.mp hy)).2.2.le)
    have eu (x) : u x = ∫ y, b.normed volume (x-y) • z y := by
      change (∫ y, z y * k (x-y)) = _
      simp [k,mul_comm]
    have ed (x) : fderiv ℝ u x = ∫ y, b.normed volume (x-y) • p y :=
      moll_deriv hz hk hk' x
    simp only [Real.norm_eq_abs,sq_abs] at e1
    simp only [Pi.sub_apply]
    simp_rw [ed,eu]
    exact (add_le_add e1 e2).trans (by linarith)
  choose u hu using fun i : ℕ => step ((1/2 : ℝ)^i) (by positivity)
  refine ⟨u,fun i => (hu i).1,?_⟩
  exact Summable.of_nonneg_of_le (fun i => integral_nonneg fun x => by positivity)
    (fun i => (hu i).2) (summable_geometric_of_lt_one (by norm_num) (by norm_num))

private lemma raise_index {S : Set (Space n)} (hS : IsCompact S)
    {g : Space n → MetricOp n} (hg : ContinuousOn g S)
    (hn : ∀ x ∈ S, ‖g x - ContinuousLinearMap.id ℝ (Space n)‖ < 1)
    {z : Space n → ℝ} {p : Space n → Space n →L[ℝ] ℝ} (hz : CompactH1 S z p) :
    MemLp (metricGrad g p) 2 volume ∧
    (∀ᵐ x ∂volume.restrict S, p x = innerSL ℝ (g x (metricGrad g p x))) := by
  have hu (x) (hx : x ∈ S) : IsUnit (g x) := by
    have e : ‖1 - g x‖ < 1 := by rw [norm_sub_rev]; exact hn x hx
    simpa using isUnit_one_sub_of_norm_lt_one e
  let D := InnerProductSpace.toDual ℝ (Space n)
  constructor
  · have hI : ContinuousOn (fun x => Ring.inverse (g x)) S := by
      intro x hx
      have ht : ContinuousAt Ring.inverse (g x) := by
        obtain ⟨u,e⟩ := hu x hx
        rw [← e]
        exact NormedRing.inverse_continuousAt u
      exact ht.comp_continuousWithinAt (hg x hx)
    obtain ⟨B,hB⟩ := hS.exists_bound_of_continuousOn hI
    have hp := hz.2.1.restrict (s := S)
    have hc : Continuous (fun t : MetricOp n × (Space n →L[ℝ] ℝ) => t.1 (D.symm t.2)) := by
      fun_prop
    have hv : MemLp (metricGrad g p) 2 (volume.restrict S) := by
      apply (hp.norm.const_mul B).mono'
      · exact hc.comp_aestronglyMeasurable
          ((hI.aestronglyMeasurable hS.measurableSet).prodMk hp.aestronglyMeasurable)
      filter_upwards [ae_restrict_mem hS.measurableSet] with x hx
      refine ((Ring.inverse (g x)).le_opNorm (D.symm (p x))).trans ?_
      rw [D.symm.norm_map]
      exact mul_le_mul_of_nonneg_right (hB x hx) (norm_nonneg _)
    apply ((memLp_indicator_iff_restrict hS.measurableSet.nullMeasurableSet).mpr hv).ae_eq
    filter_upwards [hz.2.2.1] with x hx
    by_cases h : x ∈ S
    · simp [h]
    · simp [h,metricGrad,(hx h).2]
  · filter_upwards [ae_restrict_mem hS.measurableSet] with x hx
    change p x = innerSL ℝ ((g x * Ring.inverse (g x)) (D.symm (p x)))
    rw [Ring.mul_inverse_cancel _ (hu x hx)]
    exact (D.apply_symm_apply (p x)).symm


theorem weak_entropy_lower_bound : weakLowerBound := by
  intro n
  obtain ⟨C,ε,hC,hε,h⟩ := entropy_lower_bound n
  refine ⟨C,min ε (1/2),hC,by positivity,?_⟩
  intro η he he' a r K hK hs g R hg hr hn z p hz hm τ ht ht'
  obtain ⟨δ,hd,hsub⟩ := hK.exists_cthickening_subset_open isOpen_ball hs
  let S := cthickening δ K
  have hc : IsCompact S := hK.cthickening
  have hG := graph hK hz hd
  have hsmall := le_min_iff.mp he'
  obtain ⟨hv,heq⟩ := raise_index hc (hg.continuousOn.mono hsub)
    (fun x hx => ((hn x (hsub hx)).1.trans hsmall.2).trans_lt (by norm_num)) hG
  have same (F : Space n → ℝ) (hF : ∀ x, z x = 0 → p x = 0 → F x = 0) :
      (∫ x in S, F x) = ∫ x in K, F x := by
    rw [setIntegral_eq_integral_of_ae_compl_eq_zero
      (hz.2.2.1.mono fun x hx (hx' : x ∉ S) => by
        obtain ⟨h1,h2⟩ := hx (fun h => hx' (self_subset_cthickening _ h))
        exact hF x h1 h2),
      setIntegral_eq_integral_of_ae_compl_eq_zero
        (hz.2.2.1.mono fun x hx hx' => hF x (hx hx').1 (hx hx').2)]
  have hm' : (∫ x in S, (exp (logRoot (g x)) * z x)^2) = 1 :=
    (same _ (by intro x hx _; simp [hx])).trans hm
  have hw := h η he hsmall.1 a r S hc hsub g R hg hr hn z p _ hG hv heq hm' τ ht ht'
  unfold chartW at hw ⊢
  rw [same _ (by intro x hx hp; simp [hx,metricGrad,hp])] at hw
  exact hw

end IndexGeometry.GEO12.ChartEntropy
