import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.WeightedRepresentative
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.ShrinkingCutoff
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.D03_04

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace FourVolumes.EQ01.Weighted
universe u
variable {q : Params} {E : Type u} [NormedAddCommGroup E]
  {v w : ℝ → E}

private def integrand (q : Params) (v : ℝ → E) (t s : ℝ) :=
  (ENNReal.ofReal s) ^ a q *
    (‖v t - v s‖ₑ ^ q.p / (ENNReal.ofReal (t - s)) ^ (1 + q.k * q.p))

private lemma outerMeas (hv : Mem q v) :
    AEMeasurable (fun t => ∫⁻ s in Ioo 0 t, integrand q v t s)
      (volume.restrict (Ioo 0 q.b)) := by
  let μ := volume.restrict (Ioo 0 q.b)
  let F := fun t : ℝ => (Iio t).indicator (integrand q v t)
  have hm : AEMeasurable (Function.uncurry F) (μ.prod μ) := by
    apply AEMeasurable.indicator (s := {z : ℝ × ℝ | z.2 < z.1})
      (f := fun z => integrand q v z.1 z.2) _ (measurableSet_lt measurable_snd measurable_fst)
    exact (measurable_snd.ennreal_ofReal.pow_const _).aemeasurable.mul
      (((hv.1.comp_fst.sub hv.1.comp_snd).enorm.pow_const _).div
        ((measurable_fst.sub measurable_snd).ennreal_ofReal.pow_const _).aemeasurable)
  apply hm.lintegral_prod_right.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  change (∫⁻ s in Ioo 0 q.b, (Iio t).indicator (integrand q v t) s) = _
  rw [setLIntegral_indicator measurableSet_Iio, inter_comm, show Ioo 0 q.b ∩ Iio t = Ioo 0 t from
    Set.ext fun s => ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,h.2.trans ht.2⟩,h.2⟩⟩]

private lemma addEst (q : Params) (x y : E) :
    ‖x + y‖ₑ ^ q.p ≤ (2 : ℝ≥0∞) ^ q.p * (‖x‖ₑ ^ q.p + ‖y‖ₑ ^ q.p) :=
  (ENNReal.rpow_le_rpow (enorm_add_le x y) (zero_lt_one.trans q.hp).le).trans
    (ENNReal.add_rpow_le_two_rpow_mul_rpow_add_rpow _ _ (zero_lt_one.trans q.hp).le)

lemma Mem.add (hv : Mem q v) (hw : Mem q w) : Mem q (v + w) := by
  have ht : (2 : ℝ≥0∞) ^ q.p ≠ ⊤ := by finiteness
  refine ⟨hv.1.add hw.1, ?_, ?_⟩
  · refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top ht.lt_top (ENNReal.add_lt_top.mpr
      ⟨hv.2.1,hw.2.1⟩))
    unfold lpPower
    rw [← lintegral_add_left' (f := fun t => (ENNReal.ofReal t) ^ a q * ‖v t‖ₑ ^ q.p) ((measurable_id.ennreal_ofReal.pow_const (a q)).aemeasurable.mul
      (hv.1.enorm.pow_const q.p)), ← lintegral_const_mul' _ _ ht]
    apply lintegral_mono
    intro t
    simp only [Pi.add_apply, ← mul_add, mul_left_comm ((2 : ℝ≥0∞) ^ q.p)]
    gcongr
    exact addEst _ _ _
  · refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top ht.lt_top (ENNReal.add_lt_top.mpr
      ⟨hv.2.2, hw.2.2⟩))
    unfold semiPower
    have hm := outerMeas hv
    unfold integrand at hm
    rw [← lintegral_add_left' hm, ← lintegral_const_mul' _ _ ht]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht'
    have hs := hv.1.mono_measure (Measure.restrict_mono_set volume
      (Ioo_subset_Ioo le_rfl ht'.2.le))
    have hi : AEMeasurable (integrand q v t) (volume.restrict (Ioo 0 t)) :=
      (measurable_id.ennreal_ofReal.pow_const _).aemeasurable.mul
        (((aestronglyMeasurable_const.sub hs).enorm.pow_const _).div
          ((measurable_const.sub measurable_id).ennreal_ofReal.pow_const _).aemeasurable)
    unfold integrand at hi
    rw [← lintegral_add_left' hi, ← lintegral_const_mul' _ _ ht]
    apply lintegral_mono
    intro s
    simp only [Pi.add_apply, add_sub_add_comm, div_eq_mul_inv]
    rw [← mul_add, ← add_mul, mul_left_comm ((2 : ℝ≥0∞) ^ q.p), ← mul_assoc ((2 : ℝ≥0∞) ^ q.p)]
    gcongr
    exact addEst q (v t - v s) (w t - w s)

variable [NormedSpace ℝ E]
lemma Mem.smul (hv : Mem q v) (c : ℝ) : Mem q (c • v) := by
  have hp := (zero_lt_one.trans q.hp).le
  have ht : ‖c‖ₑ ^ q.p ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp (by finiteness)
  refine ⟨hv.1.const_smul c, ?_, ?_⟩
  · unfold lpPower
    simp only [Pi.smul_apply, enorm_smul, ENNReal.mul_rpow_of_nonneg _ _ hp,
      mul_left_comm _ (‖c‖ₑ ^ q.p)]
    rw [lintegral_const_mul' _ _ ht]
    exact ENNReal.mul_lt_top ht.lt_top hv.2.1
  · unfold semiPower
    simp only [Pi.smul_apply, ← smul_sub, enorm_smul, ENNReal.mul_rpow_of_nonneg _ _ hp,
      div_eq_mul_inv, mul_assoc (‖c‖ₑ ^ q.p), mul_left_comm _ (‖c‖ₑ ^ q.p),
      lintegral_const_mul' _ _ ht]
    exact ENNReal.mul_lt_top ht.lt_top hv.2.2

theorem lowerTrace : Spec.lowerTrace.{u} := by
  intro q hk E _ _ _ _ hex
  change q.k < theta q at hk
  obtain ⟨T,K,hT,hK⟩ := hex
  obtain ⟨x,hx⟩ := exists_ne (0 : E)
  let e := ‖x‖⁻¹ • x
  have he : ‖e‖ = 1 := by simp [e, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  obtain ⟨C,_,hC⟩ := shrinkingCutoff q hk e he
  have ht : 0 < theta q := q.hk.trans hk
  have hlim : Tendsto (fun d : ℝ => |K| * (C * d ^ theta q + C * d ^ (theta q - q.k)))
      (𝓝[>] 0) (𝓝 0) := by
    have hpow (r : ℝ) (hr : 0 < r) : Tendsto (fun d : ℝ => d ^ r) (𝓝[>] 0) (𝓝 0) := by
      simpa [ContinuousWithinAt, Real.zero_rpow hr.ne'] using
        (Real.continuousAt_rpow_const (x := (0 : ℝ)) (q := r) (Or.inr hr.le)).continuousWithinAt
          (s := Ioi 0)
    simpa using (((hpow _ ht).const_mul C).add
      ((hpow _ (sub_pos.mpr hk)).const_mul C)).const_mul |K|
  obtain ⟨d,hd,hb,hd'⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and
    ((eventually_lt_nhds q.hb).filter_mono nhdsWithin_le_nhds |>.and
    (hlim.eventually (gt_mem_nhds zero_lt_one)))).exists
  obtain ⟨v,hv,h0,_,hm,hl,hs⟩ := hC d hd hb
  have h := hK ⟨v,hm⟩
  rw [hT ⟨v,hm⟩ v hv.contDiffOn (EventuallyEq.refl _ _), h0, he] at h
  have hn : 0 ≤ weightedNorm q v := add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  exact hd'.not_ge (h.trans (mul_le_mul (le_abs_self K) (add_le_add hl hs) hn (abs_nonneg K)))

theorem upperTrace : Spec.upperTrace.{u} := by
  intro q hk E _ _ _
  change theta q < q.k at hk
  obtain ⟨C,hC⟩ := representative.{u}
  obtain ⟨hp,hr⟩ := hC q hk
  let R := Spec.FiniteRep q E
  choose f hf ha hb hu using fun v : R => hr v.val v.property
  have hz : (0 : ℝ) ∈ Icc 0 q.b := ⟨le_rfl,q.hb.le⟩
  have eval (v : R) (g : ℝ → E) (hg : ContinuousOn g (Icc 0 q.b))
      (h : SameAE q v.val g) : f v 0 = g 0 := (hu v g hg h hz).symm
  let T : Spec.TraceDomain q E → E := Quotient.lift (fun v : R => f v 0) (by
    intro v w h
    exact eval v (f w) (hf w) (EventuallyEq.trans (show SameAE q v.val w.val from h) (ha w)))
  let M := max (q.b ^ (-theta q)) (q.b ^ (q.k - theta q))
  have hM : 0 < M := lt_of_lt_of_le (Real.rpow_pos_of_pos q.hb _) (le_max_left _ _)
  refine ⟨T,C q.p q.k q.μ * M,mul_pos hp hM,?_,?_,?_,?_⟩
  · intro v g hg h
    exact eval v g hg.continuousOn h
  · intro v
    refine ⟨?_,f v,hf v,ha v,rfl⟩
    change ‖f v 0‖ ≤ C q.p q.k q.μ * M * (lpNorm q v.val + seminorm q v.val)
    rw [mul_assoc, mul_add M]
    exact (hb v).trans (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_right (le_max_left _ _) ENNReal.toReal_nonneg)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) ENNReal.toReal_nonneg)) hp.le)
  · intro v w
    have h := Mem.add (q := q) (v := v.val) (w := w.val) v.property w.property
    refine ⟨h, eval ⟨_,h⟩ (f v + f w) ((hf v).add (hf w)) ?_⟩
    exact EventuallyEq.add (ha v) (ha w)
  · intro c v
    have h := Mem.smul (q := q) (v := v.val) v.property c
    refine ⟨h, eval ⟨_,h⟩ (c • f v) (continuousOn_const.smul (hf v)) ?_⟩
    exact (show v.val =ᵐ[volume.restrict (Ioo 0 q.b)] f v from ha v).mono
      fun _ h' => congrArg (c • ·) h'

end FourVolumes.EQ01.Weighted
