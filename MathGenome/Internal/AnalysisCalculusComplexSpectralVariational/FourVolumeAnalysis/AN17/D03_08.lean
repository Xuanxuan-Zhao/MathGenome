import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.D03_08
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.SobolevWeak
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.DefectMeasures
import MathGenome.Internal.VariationalMethods.VariationalNotes.Sobolev.SobolevEulerLagrange
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
open MeasureTheory Filter TopologicalSpace VariationalNotes.Sobolev
open scoped Topology ENNReal
noncomputable section
namespace FourVolumeAnalysis.AN17.Concentration
open DefectMeasures.Spec EulerLagrange
set_option maxHeartbeats 800000

variable {d : ℕ} {Ω : Opens (Domain d)} {a : Domain d}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : Domain d → E} {p t b c : ℝ}

omit [NormedSpace ℝ E] in
private lemma mass (hp : 0 < p) {μ : Measure (Domain d)}
    (hf : AEStronglyMeasurable f μ) :
    lpNorm f (ENNReal.ofReal p) μ ^ p = ∫ x, ‖f x‖ ^ p ∂μ := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by positivity) ENNReal.ofReal_ne_top hf,
    ENNReal.toReal_ofReal hp.le, Real.rpow_inv_rpow _ hp.ne']
  exact integral_nonneg fun x => by positivity

private def Scaled (Ω : Opens (Domain d)) (a : Domain d) (t b : ℝ)
    (f : Domain d → E) (v : Domain d → E) : Prop :=
  v =ᵐ[domainMeasure Ω] (fun x => b • f (t • (x - a))) ∧
  ∀ x ∉ Ω, f (t • (x - a)) = 0

private lemma weighted {v : Domain d → E}
    (hs : Scaled Ω a t b f v) (ht : 0 < t) (hb : 0 ≤ b)
    (hp : 0 < p) (he : b ^ p = c * t ^ d) (h : Domain d → ℝ) :
    (∫ x, ‖v x‖ ^ p * h x ∂domainMeasure Ω) =
    c * ∫ y, ‖f y‖ ^ p * h (t⁻¹ • y + a) := by
  let F := fun y => ‖f y‖ ^ p * h (t⁻¹ • y + a)
  calc
    _ = ∫ x, (c * t ^ d) * F (t • (x - a)) ∂domainMeasure Ω := by
      apply integral_congr_ae
      filter_upwards [hs.1] with x hx
      simp only [hx, F, inv_smul_smul₀ ht.ne', sub_add_cancel, norm_smul,
        Real.norm_eq_abs, abs_of_nonneg hb, Real.mul_rpow hb (norm_nonneg _), he, mul_assoc]
    _ = ∫ x, (c * t ^ d) * F (t • (x - a)) := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      simp [F, hs.2 x hx, Real.zero_rpow hp.ne']
    _ = _ := by
      rw [integral_const_mul, ← integral_add_right_eq_self
        (fun x => F (t • (x - a))) a]
      simp only [add_sub_cancel_right]
      rw [Measure.integral_comp_smul_of_nonneg volume F t (hR := ht.le)]
      have hd : Module.finrank ℝ (Domain d) = d := by simp [Domain, P102.U4.Space]
      rw [hd, smul_eq_mul, ← mul_assoc, mul_inv_cancel_right₀ (pow_ne_zero d ht.ne')]

private lemma norm_scale {v : Domain d → E}
    (hs : Scaled Ω a t b f v) (ht : 0 < t) (hb : 0 ≤ b)
    (hp : 0 < p) (hc : 0 ≤ c) (he : b ^ p = c ^ p * t ^ d)
    (hf : Continuous f) (hv : AEStronglyMeasurable v (domainMeasure Ω)) :
    lpNorm v (ENNReal.ofReal p) (domainMeasure Ω) =
      c * lpNorm f (ENNReal.ofReal p) volume := by
  apply (Real.rpow_left_inj lpNorm_nonneg (mul_nonneg hc lpNorm_nonneg) hp.ne').mp
  rw [mass hp hv, Real.mul_rpow hc lpNorm_nonneg, mass hp hf.aestronglyMeasurable]
  simpa only [mul_one] using weighted hs ht hb hp he (fun _ => 1)

private lemma atom {l B : ℕ → ℝ}
    {v : ℕ → Lp E Exponent.two.ennreal (domainMeasure Ω)}
    (hs : ∀ j, Scaled Ω a (l j) (B j) f (v j))
    (hl : ∀ j, 0 < l j) (ht : Tendsto l atTop atTop)
    (hb : ∀ j, 0 ≤ B j) (hp : 0 < p) (he : ∀ j, B j ^ p = l j ^ d)
    (hf : Continuous f) (hk : HasCompactSupport f) :
    WeakStar (fun j => (domainMeasure Ω).withDensity fun x => ENNReal.ofReal (‖v j x‖ ^ p))
      (ENNReal.ofReal (lpNorm f (ENNReal.ofReal p) volume ^ p) • Measure.dirac a) := by
  intro h hh hc
  let w := fun y => ‖f y‖ ^ p
  have hw : Continuous w := hf.norm.rpow_const fun _ => Or.inr hp.le
  have hwk : HasCompactSupport w :=
    hk.comp_left (g := fun z => ‖z‖ ^ p) (by simp [Real.zero_rpow hp.ne'])
  have ew (j : ℕ) :
      (∫ x, h x ∂(domainMeasure Ω).withDensity (fun x => ENNReal.ofReal (‖v j x‖ ^ p))) =
      ∫ y, w y * h ((l j)⁻¹ • y + a) := by
    rw [integral_withDensity_eq_integral_toReal_smul
      (((Lp.stronglyMeasurable (v j)).norm.measurable.pow_const p).ennreal_ofReal)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simpa only [ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) _), smul_eq_mul,
      one_mul, w] using weighted (hs j) (hl j) (hb j) hp
        (show B j ^ p = 1 * l j ^ d by rw [one_mul, he]) h
  simp only [ew]
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal
    (Real.rpow_nonneg lpNorm_nonneg _), smul_eq_mul, mass hp hf.aestronglyMeasurable,
    ← integral_mul_const]
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous hh
  apply tendsto_integral_of_dominated_convergence (fun y => ‖w y‖ * C)
  · intro n
    exact (hw.mul (hh.comp (by fun_prop : Continuous fun y : Domain d => (l n)⁻¹ • y + a))).aestronglyMeasurable
  · exact (hw.integrable_of_hasCompactSupport hwk).norm.mul_const _
  · intro n
    exact Eventually.of_forall fun y => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
  · refine Eventually.of_forall fun y => tendsto_const_nhds.mul (hh.continuousAt.tendsto.comp ?_)
    simpa using ((tendsto_inv_atTop_zero.comp ht).smul
      (tendsto_const_nhds (x := y))).add (tendsto_const_nhds (x := a))

omit [NormedSpace ℝ E] in
private lemma shrink (ha : a ∈ Ω) {l : ℕ → ℝ} (hl : ∀ j, 0 < l j)
    (ht : Tendsto l atTop atTop) (hk : HasCompactSupport f) :
    ∀ᶠ j in atTop, ∀ x ∉ Ω, f (l j • (x - a)) = 0 := by
  obtain ⟨r,hr,hrΩ⟩ := Metric.isOpen_iff.mp Ω.isOpen a ha
  obtain ⟨M,hM⟩ := isBounded_iff_forall_norm_le.mp hk.isCompact.isBounded
  filter_upwards [ht.eventually (eventually_gt_atTop (M / r))] with j hj
  intro x hx
  by_contra hn
  have h := hM _ (subset_tsupport f hn)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hl j)] at h
  apply hx
  apply hrΩ
  rw [Metric.mem_ball, dist_eq_norm]
  exact lt_of_mul_lt_mul_left (h.trans_lt ((div_lt_iff₀ hr).mp hj)) (hl j).le

private def amp (d : ℕ) (t : ℝ) := t ^ (((d : ℝ) - 2) / 2)

private lemma realize (φ : VectorTest (⊤ : Opens (Domain d)) 1)
    (hk : HasCompactSupport (bubble φ a t))
    (hs : tsupport (bubble φ a t) ⊆ (Ω : Set (Domain d))) :
    ∃ u : H1Zero Ω 1,
      (value Ω 1 Exponent.two u.val : Domain d → _) =ᵐ[domainMeasure Ω] bubble φ a t ∧
      (gradient Ω 1 Exponent.two u.val : Domain d → _) =ᵐ[domainMeasure Ω]
        fun x => (amp d t * t) • testGradient φ (t • (x - a)) := by
  have hd : ContDiff ℝ (↑(⊤ : ℕ∞)) (bubble φ a t) := by
    unfold bubble
    exact (contDiff_const (c := amp d t)).smul (φ.contDiff.comp (by fun_prop :
      ContDiff ℝ (↑(⊤ : ℕ∞)) fun x : Domain d => t • (x - a)))
  let ψ : VectorTest Ω 1 := ⟨_, hd, hk, hs⟩
  obtain ⟨w,hw⟩ := Sobolev.smooth_inclusion Ω Exponent.two ψ
  have hz : w ∈ (zeroSubmodule Ω 1 Exponent.two : Set (H1 Ω 1)) := by
    rw [Sobolev.zero_closure]
    exact subset_closure ⟨ψ,hw⟩
  refine ⟨⟨w,hz⟩, ?_, (gradient_of_smooth_value Exponent.two ψ w hw).trans ?_⟩
  · change (value Ω 1 Exponent.two w : Domain d → _) =ᵐ[domainMeasure Ω] ψ
    rw [hw]
    exact MemLp.coeFn_toLp (ψ.continuous.memLp_of_hasCompactSupport ψ.hasCompactSupport)
  refine Eventually.of_forall fun x => ?_
  have hA := ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const a).const_smul t
  have hφ := (φ.contDiff.differentiable (by simp) (t • (x - a))).hasFDerivAt
  have he : fderiv ℝ ψ x = amp d t •
      (fderiv ℝ φ (t • (x - a))).comp (t • ContinuousLinearMap.id ℝ (Domain d)) :=
    ((hφ.comp x hA).const_smul (amp d t)).fderiv
  ext ij
  simp only [testGradient, TestFunction.lineDerivCLM_eq_fderivCLM,
    TestFunction.fderivCLM_apply, le_top, ↓reduceIte, he]
  simp [mul_smul]


private lemma weak (u : ℕ → H1Zero Ω 1) {l : ℕ → ℝ} (ht : Tendsto l atTop atTop)
    (A G : ℝ)
    (hv : ∀ j, ‖value Ω 1 Exponent.two (u j).val‖ = (l j)⁻¹ * A)
    (hg : ∀ j, ‖gradient Ω 1 Exponent.two (u j).val‖ = G) :
    ∀ f : H1Zero Ω 1 →L[ℝ] ℝ, Tendsto (fun j => f (u j)) atTop (𝓝 0) := by
  have ht' : Tendsto (fun j => ‖value Ω 1 Exponent.two (u j).val‖) atTop (𝓝 0) := by
    simp only [hv]
    simpa [Function.comp_def] using (tendsto_inv_atTop_zero.comp ht).mul_const A
  have hb : Bornology.IsBounded (Set.range fun j => (u j).val) := by
    have hn : Tendsto (fun j => ‖(u j).val‖) atTop (𝓝 ((0 ^ (2 : ℝ) + G ^ (2 : ℝ)) ^ (1 / (2 : ℝ)))) := by
      simp only [Sobolev.norm_eq (m := 1) Ω Exponent.two, hg, show Exponent.two.real = 2 from rfl]
      exact (((ht'.rpow_const (Or.inr (by norm_num : (0:ℝ) ≤ 2))).add_const
        (G ^ (2 : ℝ))).rpow_const (Or.inr (by norm_num)))
    obtain ⟨C,hC⟩ := isBounded_iff_forall_norm_le.mp (Metric.isBounded_range_of_tendsto _ hn)
    refine isBounded_iff_forall_norm_le.mpr ⟨C, ?_⟩
    rintro _ ⟨j,rfl⟩
    simpa using hC _ ⟨j,rfl⟩
  have hw := Sobolev.weak_of_value Ω Exponent.two (by norm_num [Exponent.two])
    (fun j => (u j).val) (0 : H1 Ω 1) hb (by
      rw [map_zero]
      exact tendsto_zero_iff_norm_tendsto_zero.mpr ht')
  intro f
  simpa using (Sobolev.weak_zero_iff Ω Exponent.two u 0).mp hw f

omit [NormedSpace ℝ E] in
private lemma zero_density (Ω : Opens (Domain d)) (hp : 0 < p) :
    (domainMeasure Ω).withDensity (fun x =>
      ENNReal.ofReal (‖(0 : Lp E Exponent.two.ennreal (domainMeasure Ω)) x‖ ^ p)) = 0 := by
  rw [← withDensity_zero (μ := domainMeasure Ω)]
  apply withDensity_congr_ae
  filter_upwards [Lp.coeFn_zero E Exponent.two.ennreal (domainMeasure Ω)] with x hx
  rw [hx]; simp [Real.zero_rpow hp.ne']

private lemma factors (hd : 3 ≤ d) (ht : 0 < t) :
    amp d t ^ (2 : ℝ) = t⁻¹ ^ (2 : ℝ) * t ^ d ∧
    (amp d t * t) ^ (2 : ℝ) = t ^ d ∧
    amp d t ^ criticalExponent d = t ^ d := by
  have h : (2 : ℝ) < d := by exact_mod_cast hd
  have e : amp d t ^ (2 : ℝ) = t⁻¹ ^ (2 : ℝ) * t ^ d := by
    rw [amp, ← Real.rpow_mul ht.le, Real.inv_rpow ht.le, ← Real.rpow_neg ht.le,
      ← Real.rpow_natCast t d, ← Real.rpow_add ht]; ring_nf
  refine ⟨e, ?_, ?_⟩
  · rw [Real.mul_rpow (by unfold amp; positivity) ht.le, e,
      Real.rpow_two, Real.rpow_two]
    field_simp
  · rw [amp, ← Real.rpow_mul ht.le, criticalExponent,
      show ((d:ℝ)-2)/2 * (2*d/((d:ℝ)-2)) = d by field_simp, Real.rpow_natCast]

omit [NormedSpace ℝ E] in
private lemma lpTwo {v : Lp E Exponent.two.ennreal (domainMeasure Ω)} :
    ‖v‖ = lpNorm v (ENNReal.ofReal 2) (domainMeasure Ω) := Lp.norm_def v

theorem concentration : Statement := by
  intro d hd Ω a ha φ _ l hl ht
  obtain ⟨r,hr,hΩ⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (Ω.isOpen.mem_nhds ha)
  let U : Opens (Domain d) := ⟨Metric.ball a r, Metric.isOpen_ball⟩
  have hu : a ∈ U := Metric.mem_ball_self hr
  have huΩ : (U : Set (Domain d)) ⊆ Ω := Metric.ball_subset_closedBall.trans hΩ
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((shrink hu hl ht φ.hasCompactSupport).and
    (shrink hu hl ht (hasCompactSupport_testGradient φ)))
  let L := fun j => l (N+j)
  have hL (j) : 0 < L j := hl _
  have hT : Tendsto L atTop atTop :=
    ht.comp (tendsto_atTop_mono (fun j => Nat.le_add_left j N) tendsto_id)
  have hs (j) : tsupport (bubble φ a (L j)) ⊆ Metric.closedBall a r := by
    apply closure_minimal _ Metric.isClosed_closedBall
    intro x hx
    apply Metric.ball_subset_closedBall
    by_contra hn
    exact hx (by unfold bubble; rw [(hN (N+j) (Nat.le_add_right _ _)).1 x hn, smul_zero])
  have hin (j) := (hs j).trans hΩ
  have hk (j) : HasCompactSupport (bubble φ a (L j)) :=
    (isCompact_closedBall a r).of_isClosed_subset (isClosed_tsupport _) (hs j)
  choose u hv hg using fun j => realize φ (hk j) (hin j)
  let A := fun j => amp d (L j)
  let B := fun j => A j * L j
  have hA (j) : 0 ≤ A j := Real.rpow_nonneg (hL j).le _
  have hB (j) : 0 ≤ B j := mul_nonneg (hA j) (hL j).le
  have sv (j) : Scaled Ω a (L j) (A j) φ (value Ω 1 Exponent.two (u j).val) :=
    ⟨hv j, fun x hx => (hN (N+j) (Nat.le_add_right _ _)).1 x (mt (@huΩ x) hx)⟩
  have sg (j) : Scaled Ω a (L j) (B j) (testGradient φ) (gradient Ω 1 Exponent.two (u j).val) :=
    ⟨hg j, fun x hx => (hN (N+j) (Nat.le_add_right _ _)).2 x (mt (@huΩ x) hx)⟩
  have hq : 0 < criticalExponent d := by
    have : (2 : ℝ) < d := by exact_mod_cast hd
    unfold criticalExponent
    exact div_pos (by positivity) (sub_pos.mpr this)
  have h2 : (0 : ℝ) < 2 := by norm_num
  have nv (j) : ‖value Ω 1 Exponent.two (u j).val‖ = (L j)⁻¹ * lpNorm φ 2 volume := by
    rw [lpTwo]
    simpa using norm_scale (sv j) (hL j) (hA j) h2 (inv_nonneg.mpr (hL j).le)
      (factors hd (hL j)).1 φ.continuous (Lp.stronglyMeasurable _).aestronglyMeasurable
  have ng (j) : ‖gradient Ω 1 Exponent.two (u j).val‖ = lpNorm (testGradient φ) 2 volume := by
    rw [lpTwo]
    simpa using norm_scale (sg j) (hL j) (hB j) h2 zero_le_one
      (by simpa using (factors hd (hL j)).2.1) (continuous_testGradient φ)
      (Lp.stronglyMeasurable _).aestronglyMeasurable
  refine ⟨N,u,fun j => ⟨hin j,hv j,nv j,ng j,?_⟩,weak u hT _ _ nv ng,?_⟩
  · simpa using norm_scale (sv j) (hL j) (hA j) hq zero_le_one
      (by simpa using (factors hd (hL j)).2.2) φ.continuous
      (Lp.stronglyMeasurable _).aestronglyMeasurable
  have ha' : a ∈ closure (Ω : Set (Domain d)) := subset_closure ha
  refine ⟨hd, Measure.smul_finite _ ENNReal.ofReal_ne_top,
    Measure.smul_finite _ ENNReal.ofReal_ne_top, ?_, ?_, ?_, ?_⟩
  · simp [Measure.smul_apply, Measure.dirac_apply, ha']
  · simp [Measure.smul_apply, Measure.dirac_apply, ha']
  · have h := atom (v := fun j => gradient Ω 1 Exponent.two (u j).val) sg hL hT hB h2
      (fun j => (factors hd (hL j)).2.1) (continuous_testGradient φ) (hasCompactSupport_testGradient φ)
    have hz := zero_density (E := Gradient 1 d) Ω h2
    norm_num [gradientDensity, map_zero] at hz h ⊢
    rwa [hz, zero_add]
  · have h := atom (v := fun j => value Ω 1 Exponent.two (u j).val) sv hL hT hA hq
      (fun j => (factors hd (hL j)).2.2) φ.continuous φ.hasCompactSupport
    have hz := zero_density (E := VariationalNotes.Sobolev.Vector 1) Ω hq
    simp only [criticalDensity, ZeroMemClass.coe_zero, map_zero] at hz ⊢
    rwa [hz, zero_add]

end FourVolumeAnalysis.AN17.Concentration
