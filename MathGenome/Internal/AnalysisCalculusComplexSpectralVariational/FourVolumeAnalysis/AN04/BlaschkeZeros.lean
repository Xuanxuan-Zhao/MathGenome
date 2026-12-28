import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.BlaschkeZeros
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.CircleMeasure
import Mathlib.Analysis.Complex.JensenFormula

noncomputable section
namespace FourVolumeAnalysis.AN04.BlaschkeZeros
open HardySpec Real Metric Filter MeromorphicOn MeromorphicAt
open scoped Topology Real

abbrev Occurrence : BlaschkeZerosSpec.OccurrenceType := BlaschkeZerosSpec.Occurrence
def point : BlaschkeZerosSpec.pointType := @BlaschkeZerosSpec.point
def B : BlaschkeZerosSpec.BType := BlaschkeZerosSpec.B

variable {p : ℝ} {f : Disk → ℂ}

private lemma analytic (hf : f ∈ Hardy.Hp p) : AnalyticOnNhd ℂ (extend f) disk :=
  DifferentiableOn.analyticOnNhd hf.2.1 isOpen_ball

theorem finiteOrder (hf : f ∈ Hardy.Hp p) (hne : f ≠ 0) (z : ℂ) (hz : z ∈ disk) :
    analyticOrderAt (extend f) z ≠ ⊤ := by
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hne
  have h : extend f x ≠ 0 := by
    simpa [extend, ExpandedFA.PartIV.HardyDiskSpec.zeroExtend, x.property] using hx
  apply (analytic hf).analyticOrderAt_ne_top_of_isPreconnected
    (convex_ball (0 : ℂ) 1).isPreconnected x.property hz
  rw [((analytic hf) x x.property).analyticOrderAt_eq_zero.mpr h]
  simp

private lemma power_eq (f : Disk → ℂ) (p r : ℝ) :
    circleAverage (fun z => ‖extend f z‖ ^ p) 0 r = Hardy.powerMean p f r := by
  have h := CircleMeasure.integral_angle (fun ζ => ‖extend f (r * (ζ : ℂ))‖ ^ p)
  rw [← CircleMeasure.integral_comp] at h
  simp only [CircleMeasure.coe_circleEquiv, Circle.coe_exp] at h
  simpa only [circleAverage, circleMap, zero_add] using! h.symm

private lemma onBall (hf : f ∈ Hardy.Hp p) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    AnalyticOnNhd ℂ (extend f) (closedBall 0 |r|) :=
  (analytic hf).mono (closedBall_subset_ball (by rw [abs_of_pos hr.1]; exact hr.2))

private lemma mean_bound (hf : f ∈ Hardy.Hp p) :
    ∃ M : ℝ, ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      circleAverage (fun z => log ‖extend f z‖) 0 r ≤ M := by
  obtain ⟨hp, hhol, C, hC⟩ := hf
  refine ⟨p⁻¹ * C ^ p, fun r hr => ?_⟩
  have ha := (onBall (p := p) (f := f) ⟨hp, hhol, C, hC⟩ hr).mono sphere_subset_closedBall
  calc
    _ ≤ circleAverage (fun z => p⁻¹ • (‖extend f z‖ ^ p)) 0 r := by
      apply circleAverage_mono ha.meromorphicOn.circleIntegrable_log_norm
      · exact ((continuousOn_const (c := p⁻¹)).smul
          (ha.continuousOn.norm.rpow_const (fun _ _ => Or.inr hp.le))).circleIntegrable'
      intro z _
      rw [smul_eq_mul, ← div_eq_inv_mul, le_div_iff₀ hp, mul_comm]
      rcases eq_zero_or_norm_pos (extend f z) with h | h
      · simp [h, Real.zero_rpow hp.ne']
      rw [← log_rpow h]
      linarith [log_le_sub_one_of_pos (rpow_pos_of_pos h p)]
    _ ≤ _ := by
      rw [circleAverage_fun_smul, smul_eq_mul, power_eq, ← Hardy.Mp_rpow hp]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply rpow_le_rpow _ (hC r hr) hp.le
      exact rpow_nonneg (MeasureTheory.integral_nonneg fun _ => rpow_nonneg (norm_nonneg _) _) _

private lemma div_eq (hf : f ∈ Hardy.Hp p) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) |r|) :
    (divisor (extend f) (closedBall 0 |r|) z : ℝ) = ((analyticOrderAt (extend f) z).toNat : ℝ) := by
  rw [(onBall hf hr).divisor_apply hz]
  generalize analyticOrderAt (extend f) z = n
  induction n using ENat.recTopCoe <;> simp

private def mult (f : Disk → ℂ) (a : ℂ) : ℝ :=
  (analyticOrderAt (extend f) a).toNat

private lemma selection (hf : f ∈ Hardy.Hp p) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (s : Finset ℂ) (hs : ∀ a ∈ s, ‖a‖ < r) :
    (∑ a ∈ s, mult f a * log (r * ‖a‖⁻¹)) + mult f 0 * log r +
      log ‖meromorphicTrailingCoeffAt (extend f) 0‖ ≤
        circleAverage (fun z => log ‖extend f z‖) 0 r := by
  classical
  have ha := onBall hf hr
  let D := divisor (extend f) (closedBall 0 |r|)
  let w := fun a : ℂ => (D a : ℝ) * log (r * ‖(0 : ℂ) - a‖⁻¹)
  have hw : (Function.support w).Finite := by
    refine (D.finiteSupport (isCompact_closedBall ..)).subset ?_
    intro a h e
    exact h (by simp [w, e])
  rw [ha.meromorphicOn.circleAverage_log_norm hr.1.ne', div_eq hf hr (z := 0) (by simp)]
  refine add_le_add (add_le_add ?_ le_rfl) le_rfl
  change _ ≤ ∑ᶠ a, w a
  let t := s ∪ hw.toFinset
  rw [finsum_eq_sum_of_support_subset w (s := t) (by
    intro a h
    exact Finset.mem_union_right _ (hw.mem_toFinset.mpr h))]
  calc
    _ = ∑ a ∈ s, w a := by
      refine Finset.sum_congr rfl fun a ha' => ?_
      have h : a ∈ closedBall (0 : ℂ) |r| := by
        simpa [mem_closedBall, abs_of_pos hr.1] using (hs a ha').le
      simp [w, D, mult, div_eq hf hr h]
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_union_left)
      intro a _ _
      by_cases h : a ∈ closedBall (0 : ℂ) |r|
      · unfold w D
        rw [div_eq hf hr h, zero_sub, norm_neg]
        apply mul_nonneg (by positivity)
        by_cases h0 : a = 0
        · simp [h0]
        apply log_nonneg
        rw [← div_eq_mul_inv, one_le_div (norm_pos_iff.mpr h0)]
        simpa [mem_closedBall, abs_of_pos hr.1] using h
      · simp [w, D, Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ h]

private abbrev Z (f : Disk → ℂ) := {z : ℂ // z ∈ disk ∧ extend f z = 0}

private lemma inside (a : Z f) : ‖a.val‖ < 1 := by
  simpa [disk, ExpandedFA.PartIV.HardyDiskSpec.disk, mem_ball] using a.property.1

private lemma weighted (hf : f ∈ Hardy.Hp p) :
    Summable (fun a : Z f => mult f a.val * (-log ‖a.val‖)) := by
  classical
  obtain ⟨M,hM⟩ := mean_bound hf
  let L := log ‖meromorphicTrailingCoeffAt (extend f) 0‖
  apply summable_of_sum_le (c := M - L)
  · intro a
    exact mul_nonneg (by unfold mult; positivity)
      (neg_nonneg.mpr (log_nonpos (norm_nonneg _) (inside a).le))
  intro s
  let t := s.image (fun a => a.val)
  have ht : ∀ a ∈ t, ‖a‖ < 1 := by
    intro a ha
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp ha
    exact inside b
  have hlim : Tendsto (fun r : ℝ => ∑ a ∈ t, mult f a * log (r * ‖a‖⁻¹))
      (𝓝[<] 1) (𝓝 (∑ a ∈ t, mult f a * (-log ‖a‖))) := by
    apply tendsto_finsetSum
    intro a _
    by_cases h0 : a = 0
    · simp [h0]
    have h : Tendsto (fun r : ℝ => r) (𝓝[<] 1) (𝓝 1) := nhdsWithin_le_nhds
    have h' := (h.mul_const ‖a‖⁻¹).log (by simp [h0])
    simpa using h'.const_mul (mult f a)
  have hl : Tendsto log (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (s := Set.Iio (1 : ℝ)) (continuousAt_log one_ne_zero).tendsto)
  have bound : (∑ a ∈ t, mult f a * (-log ‖a‖)) + mult f 0 * 0 + L ≤ M := by
    apply le_of_tendsto ((hlim.add (hl.const_mul (mult f 0))).add_const L)
    have he : ∀ᶠ r in 𝓝[<] (1 : ℝ), ∀ a ∈ t, ‖a‖ < r :=
      (eventually_all_finset t).mpr fun a ha =>
        (eventually_gt_nhds (ht a ha)).filter_mono nhdsWithin_le_nhds
    filter_upwards [he, (eventually_gt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with r hs hr hr'
    exact (selection hf ⟨hr,hr'⟩ t hs).trans (hM r ⟨hr,hr'⟩)
  unfold t at bound
  rw [Finset.sum_image (fun _ _ _ _ h => Subtype.ext h), mul_zero, add_zero] at bound
  exact le_sub_iff_add_le.mpr bound

private lemma repeatWeight (w : ℂ → ℝ) (hw : ∀ a : Z f, 0 ≤ w a.val)
    (hs : Summable (fun a : Z f => mult f a.val * w a.val)) :
    Summable (fun i : Occurrence f => w (point i)) := by
  change Summable (fun i : Σ a : Z f, Fin (analyticOrderAt (extend f) a.val).toNat =>
    w i.1.val)
  refine (summable_sigma_of_nonneg (fun i => hw i.1)).mpr
    ⟨fun _ => (hasSum_fintype _).summable, ?_⟩
  simpa [tsum_fintype, mult] using hs

theorem logSummable (hf : f ∈ Hardy.Hp p) (_hne : f ≠ 0) :
    Summable (fun j : {i : Occurrence f // point i ≠ 0} => -log ‖point j.val‖) :=
  (repeatWeight (fun z => -log ‖z‖)
    (fun a => neg_nonneg.mpr (log_nonpos (norm_nonneg _) (inside a).le))
    (weighted hf)).subtype (fun i => point i ≠ 0)

theorem blaschke (hf : f ∈ Hardy.Hp p) (_hne : f ≠ 0) :
    Summable (fun j : Occurrence f => 1 - ‖point j‖) := by
  classical
  apply repeatWeight (fun z => 1 - ‖z‖) (fun a => sub_nonneg.mpr (inside a).le)
  have h0 : Summable (fun a : Z f => if a.val = 0 then mult f 0 else 0) := by
    have h : Summable (fun z : ℂ => if z = 0 then mult f 0 else 0) :=
      summable_of_ne_finset_zero (s := {0}) (by simp +contextual)
    exact h.subtype _
  refine ((weighted hf).add h0).of_nonneg_of_le
    (fun a => mul_nonneg (by unfold mult; positivity) (sub_nonneg.mpr (inside a).le)) ?_
  intro a
  by_cases h : a.val = 0
  · simp [h]
  rw [ite_eq_right h, add_zero]
  exact mul_le_mul_of_nonneg_left (by linarith [log_le_sub_one_of_pos (norm_pos_iff.mpr h)])
    (by unfold mult; positivity)

end FourVolumeAnalysis.AN04.BlaschkeZeros
