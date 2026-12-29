import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.PointRecovery
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.DampedKernels
import Mathlib.MeasureTheory.Integral.IntervalIntegral.MeanValue

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace JointExpansions.AN16.PointRecovery
open intervalIntegral

private lemma foldIntegral (F : ℝ → ℝ)
    (hF : ∀ a b, IntervalIntegrable F volume a b) (r : ℝ) :
    (∫ v in -r..r, F v) = ∫ v in (0:ℝ)..r, F (-v) + F v := by
  have hn : IntervalIntegrable (fun v => F (-v)) volume 0 r := by
    simpa using (IntervalIntegrable.iff_comp_neg (f := F) (by simp)).mp (hF 0 (-r))
  rw [intervalIntegral.integral_add hn (hF _ _), integral_comp_neg, neg_zero,
    integral_add_adjacent_intervals (hF _ _) (hF _ _)]

private lemma weighted (K F : ℝ → ℝ) {d : ℝ} (hd : 0 < d)
    (hp : ∀ x, 0 ≤ K x) (he : ∀ x, K (-x) = K x)
    (hm : AntitoneOn K (Ici 0))
    (hf : ∀ a b, IntervalIntegrable F volume a b)
    (hw : Integrable (fun v => K v * F v))
    (h : ∀ r ∈ Ioc 0 d, (∫ v in -r..r, F v) ≤ 0) :
    (∫ v in Icc (-d) d, K v * F v) ≤ 0 := by
  have hn : IntervalIntegrable (fun v => F (-v)) volume 0 d := by
    simpa using (IntervalIntegrable.iff_comp_neg (f := F) (by simp)).mp (hf 0 (-d))
  obtain ⟨r, hr, eq⟩ := exists_eq_const_mul_intervalIntegral_of_nonneg_of_antitoneOn
    hd.le (hp d) (hm.mono Icc_subset_Ici_self) (hn.add (hf 0 d))
  rw [integral_Icc_eq_integral_Ioc, ← integral_of_le (by linarith : -d ≤ d),
    foldIntegral _ (fun _ _ => hw.intervalIntegrable)]
  simp only [he, ← mul_add]
  rw [eq, ← foldIntegral F hf]
  apply mul_nonpos_of_nonneg_of_nonpos (hp _)
  rcases hr.1.eq_or_lt with e|e
  · subst r
    simp
  exact h r ⟨e, hr.2⟩

private lemma radius {g : ℝ → ℂ} (hg : Integrable g) {u : ℝ} {l : ℂ}
    (hl : HasLebesgueValue g u l) {η : ℝ} (hη : 0 < η) :
    ∃ d : ℝ, 0 < d ∧ ∀ r ∈ Ioc 0 d,
      (∫ v in -r..r, ‖g (u-v) - l‖ - η) ≤ 0 := by
  obtain ⟨d, hd, H⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (hl.2.eventually (gt_mem_nhds hη))
  refine ⟨d, hd, fun r hr => ?_⟩
  have hr0 : 0 < r := hr.1
  have B := (div_lt_iff₀ (by positivity : 0 < 2*r)).mp (H hr)
  have hi : IntervalIntegrable (fun v => ‖g (u-v) - l‖) volume (-r) r :=
    ((hg.comp_sub_left u).intervalIntegrable.sub intervalIntegrable_const).norm
  rw [intervalIntegral.integral_sub hi intervalIntegrable_const,
    integral_comp_sub_left (fun x => ‖g x - l‖), sub_neg_eq_add,
    integral_of_le (by linarith : u-r ≤ u+r), ← integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_const, smul_eq_mul]
  linarith

private lemma tail {g : ℝ → ℂ} (hg : Integrable g) (u : ℝ) (l : ℂ)
    (K : ℝ → ℝ) {d η : ℝ} (hd : 0 < d) (hη : 0 < η)
    (hp : ∀ x, 0 ≤ K x) (hi : Integrable K) (he : ∀ x, K (-x) = K x)
    (hm : AntitoneOn K (Ici 0))
    (hw : Integrable (fun v => K v * (‖g (u-v) - l‖ - η))) :
    (∫ v in (Icc (-d) d)ᶜ, K v * (‖g (u-v) - l‖ - η)) ≤
      K d * (∫ x, ‖g x‖) + (∫ v in {v : ℝ | d ≤ |v|}, K v) * ‖l‖ := by
  have sub : (Icc (-d) d)ᶜ ⊆ {v : ℝ | d ≤ |v|} :=
    fun v hv => le_of_not_ge fun h => hv (abs_le.mp h)
  have h1 := (hg.norm.comp_sub_left u).const_mul (K d)
  have h2 := hi.mul_const ‖l‖
  refine (setIntegral_mono_on hw.integrableOn (h1.add h2).integrableOn
    measurableSet_Icc.compl ?_).trans ?_
  · intro v hv
    change K v * _ ≤ K d * ‖g (u-v)‖ + K v * ‖l‖
    have b : K v ≤ K d := by
      have b := hm (mem_Ici.mpr hd.le) (mem_Ici.mpr (abs_nonneg v)) (sub hv)
      rcases le_total 0 v with h|h
      · rwa [abs_of_nonneg h] at b
      rwa [abs_of_nonpos h, he] at b
    calc
      _ ≤ K v * (‖g (u-v)‖ + ‖l‖) :=
        mul_le_mul_of_nonneg_left ((sub_le_self _ hη.le).trans (norm_sub_le _ _)) (hp v)
      _ ≤ _ := by rw [mul_add]; gcongr
  · simp only [Pi.add_apply]
    rw [MeasureTheory.integral_add h1.integrableOn h2.integrableOn]
    apply add_le_add
    · refine (setIntegral_le_integral h1 (ae_of_all _ fun v =>
        mul_nonneg (hp _) (norm_nonneg _))).trans ?_
      rw [MeasureTheory.integral_const_mul, integral_sub_left_eq_self (fun x => ‖g x‖)]
    · rw [MeasureTheory.integral_mul_const]
      exact mul_le_mul_of_nonneg_right (setIntegral_mono_set hi.integrableOn
        (ae_of_all _ hp) (ae_of_all _ fun _ hx => sub hx)) (norm_nonneg _)

private lemma recover {K m : ℝ → ℝ → ℝ} {J : Expected.dampedInverseType}
    (hk : KernelProperties K) (hj : DampedFormula m K J)
    (g : ℝ → ℂ) (hg : Integrable g) (u : ℝ) (l : ℂ) (hl : HasLebesgueValue g u l) :
    Tendsto (fun ε => J g hg ε u) (𝓝[>] 0) (𝓝 l) := by
  refine Metric.tendsto_nhds.mpr fun t ht => ?_
  have hp' := half_pos ht
  obtain ⟨d, hd, H⟩ := radius hg hl hp'
  obtain ⟨htail, hval⟩ := hk.2 d hd
  have hlim := (hval.mul_const (∫ x, ‖g x‖)).add (htail.mul_const ‖l‖)
  simp only [zero_mul, add_zero] at hlim
  filter_upwards [self_mem_nhdsWithin, hlim.eventually (gt_mem_nhds hp')] with ε hε hsmall
  obtain ⟨hp, hi, mass, he, hm⟩ := hk.1 ε hε
  obtain ⟨_, hc, eq⟩ := hj g hg ε hε u
  simp only [← Complex.real_smul] at hc eq
  have hnorm : ∀ v, ‖K ε v • g (u-v) - K ε v • l‖ = K ε v * ‖g (u-v) - l‖ := by
    intro v
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hp v)]
  have hi' := (hc.sub (hi.smul_const l)).norm
  simp only [Pi.sub_apply, hnorm] at hi'
  have hw : Integrable (fun v => K ε v * (‖g (u-v) - l‖ - t/2)) := by
    simp only [mul_sub]
    exact hi'.sub (hi.mul_const _)
  have hin := weighted (K ε) (fun v => ‖g (u-v) - l‖ - t/2) hd hp he hm
    (fun a b => (((hg.comp_sub_left u).intervalIntegrable.sub
      intervalIntegrable_const).norm.sub intervalIntegrable_const)) hw H
  have hout := tail hg u l (K ε) hd hp' hp hi he hm hw
  have B := add_lt_add_of_le_of_lt hin (hout.trans_lt hsmall)
  rw [integral_add_compl measurableSet_Icc hw, zero_add] at B
  simp only [mul_sub] at B
  rw [MeasureTheory.integral_sub hi' (hi.mul_const _),
    MeasureTheory.integral_mul_const, mass, one_mul] at B
  have A := norm_integral_le_integral_norm
    (fun v => K ε v • g (u-v) - K ε v • l) (μ := volume)
  rw [MeasureTheory.integral_sub hc (hi.smul_const l), _root_.integral_smul_const,
    mass, one_smul] at A
  simp only [hnorm] at A
  rw [dist_eq_norm, eq]
  exact A.trans_lt (by linarith)

theorem pointRecovery : Expected.pointRecovery := by
  intro g hg u l hl
  exact ⟨recover DampedKernels.abelDamping.1 DampedKernels.abelDamping.2 g hg u l hl,
    recover DampedKernels.gaussianDamping.1 DampedKernels.gaussianDamping.2 g hg u l hl⟩

end JointExpansions.AN16.PointRecovery
