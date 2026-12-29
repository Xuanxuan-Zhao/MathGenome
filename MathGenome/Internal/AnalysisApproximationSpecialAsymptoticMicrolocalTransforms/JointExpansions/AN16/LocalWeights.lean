import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.LocalWeights
import Mathlib.MeasureTheory.Function.JacobianOneDim

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace JointExpansions.AN16

private abbrev J (x r : ℝ) := Icc (x-r) (x+r)

private lemma small {x : ℝ} {p : ℝ → Prop} (h : ∀ᶠ y in 𝓝 x, p y) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ y ∈ J x r, p y := by
  obtain ⟨d, hd, hp⟩ := Metric.eventually_nhds_iff.mp h
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hd)] with r hr
  intro y hy
  apply hp
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [hy.1, hy.2, show r < d from hr]

private lemma localInt {f : ℝ → ℂ} {x : ℝ} {l : ℂ} (h : HasLebesgueValue f x l) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), IntegrableOn f (J x r) := by
  obtain ⟨d, hd, hi⟩ := h.1
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hd)] with r hr
  exact hi.mono_set (Icc_subset_Icc (sub_le_sub_left (le_of_lt hr) _) (by gcongr))

private lemma osc {f : ℝ → ℂ} {x r : ℝ} (h : IntegrableOn f (J x r)) (l : ℂ) :
    IntegrableOn (fun y => ‖f y - l‖) (J x r) :=
  (h.sub (integrableOn_const (C := l) measure_Icc_lt_top.ne)).norm

private lemma expInt {f : ℝ → ℂ} {a r : ℝ}
    (h : IntegrableOn f (Real.exp '' J a r)) :
    IntegrableOn (fun u => f (Real.exp u)) (J a r) := by
  have hi := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Icc
    (fun u _ => (Real.hasDerivAt_exp u).hasDerivWithinAt) Real.exp_injective.injOn f).mp h
  have ht := hi.continuousOn_smul (f := fun u => Real.exp (-u)) (by fun_prop) isCompact_Icc
  simpa only [abs_of_pos (Real.exp_pos _), smul_smul, ← Real.exp_add, neg_add_cancel,
    Real.exp_zero, one_smul] using ht

private lemma scaleRadius {C : ℝ} (hC : 0 < C) :
    Tendsto (fun r => C*r) (𝓝[>] (0:ℝ)) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa using (tendsto_const_nhds (x := C)).mul
      (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0))
  · filter_upwards [self_mem_nhdsWithin] with r hr using mul_pos hC hr

private lemma logEstimate {x : ℝ} {f : ℝ → ℂ} {l : ℂ}
    (h : HasPositiveLebesgueValue f x l) :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧ ∀ᶠ r : ℝ in 𝓝[>] 0,
      IntegrableOn (fun u => f (Real.exp u)) (J (Real.log x) r) ∧
      (∫ u in J (Real.log x) r, ‖f (Real.exp u) - l‖) / (2*r) ≤
      K * ((∫ y in J x (C*r), ‖f y - l‖) / (2*(C*r))) := by
  let a := Real.log x
  have hx := h.1
  obtain ⟨C,hC,hb⟩ := (Real.hasDerivAt_exp a).isBigO_sub.exists_pos
  have ht := scaleRadius hC
  have ha : x / 2 < Real.exp a := by rw [Real.exp_log hx]; linarith
  refine ⟨C, (2/x)*C, hC, by positivity, ?_⟩
  filter_upwards [small hb.bound, small (Real.continuous_exp.continuousAt.eventually
    (lt_mem_nhds ha)), ht.eventually (localInt h.2), self_mem_nhdsWithin] with r hb he hi hr
  change 0 < r at hr
  have hs : Real.exp '' J a r ⊆ J x (C*r) := by
    rintro _ ⟨u,hu,rfl⟩
    have hu' := hb u hu
    simp only [a, Real.exp_log hx, Real.norm_eq_abs] at hu'
    have hd : |u - a| ≤ r := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hw := abs_le.mp (hu'.trans (mul_le_mul_of_nonneg_left hd hC.le))
    exact ⟨by linarith [hw.1], by linarith [hw.2]⟩
  have hf := expInt (hi.mono_set hs)
  refine ⟨hf, ?_⟩
  let g := fun y => ‖f y - l‖
  have hg : IntegrableOn g (J x (C*r)) := osc hi l
  have hm := setIntegral_mono_set hg (Eventually.of_forall (fun y => norm_nonneg _))
    hs.eventuallySubset
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Icc
    (fun u _ => (Real.hasDerivAt_exp u).hasDerivWithinAt) Real.exp_injective.injOn] at hm
  have hj := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Icc
    (fun u _ => (Real.hasDerivAt_exp u).hasDerivWithinAt) Real.exp_injective.injOn g).mp
      (hg.mono_set hs)
  have hle : (∫ u in J a r, g (Real.exp u)) ≤ (2/x) * ∫ y in J x (C*r), g y := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 2/x))
    rw [← integral_const_mul]
    apply setIntegral_mono_on (osc hf l) (hj.const_mul _) measurableSet_Icc
    intro u hu
    change g (Real.exp u) ≤ 2/x * (|Real.exp u| * g (Real.exp u))
    rw [← mul_assoc, abs_of_pos (Real.exp_pos _)]
    apply le_mul_of_one_le_left (norm_nonneg _)
    rw [div_mul_eq_mul_div, le_div_iff₀ hx]
    linarith [show x/2 < Real.exp u from he u hu]
  refine (div_le_div_of_nonneg_right hle (by positivity : 0 ≤ 2*r)).trans_eq ?_
  change 2/x * (∫ y in J x (C*r), g y) / (2*r) = 2/x*C * ((∫ y in J x (C*r), g y) / (2*(C*r)))
  field_simp

theorem logMeanBound : Expected.logMeanBound := by
  intro x f l h
  obtain ⟨C,K,hC,hK,he⟩ := logEstimate h
  exact ⟨C,K,hC,hK,he.mono fun _ hr => hr.2⟩

private lemma nonnegMean (f : ℝ → ℂ) (x : ℝ) (l : ℂ) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), 0 ≤ (∫ y in J x r, ‖f y - l‖) / (2*r) := by
  filter_upwards [self_mem_nhdsWithin] with r hr
  change 0 < r at hr
  exact div_nonneg (integral_nonneg fun _ => norm_nonneg _) (by positivity)

private lemma logValue {x : ℝ} {f : ℝ → ℂ} {l : ℂ}
    (h : HasPositiveLebesgueValue f x l) :
    HasLebesgueValue (fun u => f (Real.exp u)) (Real.log x) l := by
  obtain ⟨C,K,hC,_,he⟩ := logEstimate h
  obtain ⟨r,hr,hi⟩ := (he.and self_mem_nhdsWithin).exists
  refine ⟨⟨r,hi,hr.1⟩, ?_⟩
  have ht := scaleRadius hC
  have hl := (h.2.2.comp ht).const_mul K
  rw [mul_zero] at hl
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
    (nonnegMean _ _ _) (he.mono fun _ h => h.2)

private lemma weighted {x : ℝ} {f g : ℝ → ℂ} {l : ℂ}
    (h : HasLebesgueValue f x l) (w : ℝ → ℝ) (hw : Continuous w)
    (hd : DifferentiableAt ℝ w x) (he : ∀ᶠ y in 𝓝 x, g y = w y • f y) :
    HasLebesgueValue g x (w x • l) := by
  obtain ⟨D,hD,hb⟩ := hd.hasDerivAt.isBigO_sub.exists_pos
  let B := ‖w x‖ + 1
  have hB : ‖w x‖ < B := by unfold B; linarith
  have hint : ∀ᶠ r : ℝ in 𝓝[>] 0, IntegrableOn g (J x r) := by
    filter_upwards [localInt h, small he] with r hi he
    exact (hi.continuousOn_smul hw.continuousOn isCompact_Icc).congr_fun
      (fun y hy => (he y hy).symm) measurableSet_Icc
  obtain ⟨r,hi,hr⟩ := (hint.and self_mem_nhdsWithin).exists
  refine ⟨⟨r,hr,hi⟩, ?_⟩
  have ht : Tendsto (fun r : ℝ => D*r*‖l‖) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_id.mono_left nhdsWithin_le_nhds :
      Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0)).const_mul D).mul_const ‖l‖
  have hl := (h.2.const_mul B).add ht
  rw [mul_zero, zero_add] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
    (nonnegMean _ _ _) ?_
  filter_upwards [localInt h, hint, small he, small hb.bound,
    small (hw.norm.continuousAt.eventually (gt_mem_nhds hB)), self_mem_nhdsWithin]
    with r hf hg he hd' hw' hr
  change 0 < r at hr
  have h₁ : IntegrableOn (fun y => B * ‖f y - l‖) (J x r) := (osc hf l).const_mul B
  have h₂ : IntegrableOn (fun _ => D*r*‖l‖) (J x r) :=
    integrableOn_const measure_Icc_lt_top.ne
  have hle : (∫ y in J x r, ‖g y - w x • l‖) ≤
      ∫ y in J x r, B * ‖f y - l‖ + D*r*‖l‖ := by
    apply setIntegral_mono_on (osc hg _) (Integrable.add h₁ h₂) measurableSet_Icc
    intro y hy
    have hy' : ‖y - x‖ ≤ r := by
      rw [Real.norm_eq_abs]
      exact abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
    rw [he y hy, show w y • f y - w x • l =
        w y • (f y - l) + (w y - w x) • l by rw [smul_sub, sub_smul]; abel]
    apply (norm_add_le _ _).trans
    rw [norm_smul, norm_smul]
    exact add_le_add (mul_le_mul_of_nonneg_right (le_of_lt (hw' y hy)) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right ((hd' y hy).trans
        (mul_le_mul_of_nonneg_left hy' hD.le)) (norm_nonneg _))
  rw [integral_add h₁ h₂, integral_const_mul, setIntegral_const, J, Real.volume_real_Icc,
    show x+r-(x-r) = 2*r by ring, max_eq_left (by positivity), smul_eq_mul] at hle
  apply (div_le_div_of_nonneg_right hle (by positivity : 0 ≤ 2*r)).trans_eq
  field_simp

theorem laplaceLebesgueValue : Expected.laplaceLebesgueValue := by
  intro c t f l _ h
  apply weighted h.2 (fun y => Real.exp (-c*y)) (by fun_prop) (by fun_prop)
  filter_upwards [lt_mem_nhds h.1] with y hy
  exact indicator_of_mem (show y ∈ Ioi (0:ℝ) from hy) _

theorem mellinLebesgueValue : Expected.mellinLebesgueValue := by
  intro c x f l _ h
  exact weighted (logValue h) (fun u => Real.exp (c*u)) (by fun_prop) (by fun_prop)
    (Eventually.of_forall fun _ => rfl)

end JointExpansions.AN16
