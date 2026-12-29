import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.D01_03
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.OsgoodScalar
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Real
open Set MeasureTheory Filter Real
open scoped Topology

noncomputable section
namespace FourVolumes.EQ02.Bihari

private theorem upper {s t a : ℝ} {k ω u : ℝ → ℝ}
    (hw : OsgoodModulus ω) (h : Data s t a k ω u) :
    ∃ v : ℝ → ℝ, AbsolutelyContinuousOnInterval v s t ∧ v s = a ∧
      (∀ r ∈ Icc s t, a ≤ v r ∧ u r ≤ v r) ∧
      ∀ᵐ r ∂volume.restrict (Icc s t), deriv v r ≤ k r * ω (v r) := by
  obtain ⟨st, ik, hk, cu, hu, bound⟩ := h
  let f := fun r => k r * ω (u r)
  let v := fun r => a + ∫ x in s..r, f x
  have vs : v s = a := by simp [v]
  have hi : IntervalIntegrable f volume s t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le st).mpr
      (ik.mul_continuousOn (hw.1.comp cu (fun r hr => hu r hr)) isCompact_Icc)
  obtain ⟨ac, dv⟩ := ACVector.ac_of_primitive (x := v) hi (fun r _ => by rw [vs])
  rw [uIcc_of_le st] at dv
  have nn : 0 ≤ᵐ[volume.restrict (Icc s t)] f := by
    filter_upwards [hk, ae_restrict_mem measurableSet_Icc] with r kr hr
    exact mul_nonneg kr (hw.2.2.1.ge.trans (hw.2.1 (mem_Ici.mpr le_rfl) (hu r hr) (hu r hr)))
  refine ⟨v, ac, vs, fun r hr => ⟨le_add_of_nonneg_right ?_, bound r hr⟩, ?_⟩
  · exact intervalIntegral.integral_nonneg_of_ae_restrict hr.1
      (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc le_rfl hr.2) nn)
  filter_upwards [dv, hk, ae_restrict_mem measurableSet_Icc] with r dr kr hr
  rw [dr.deriv]
  exact mul_le_mul_of_nonneg_left (hw.2.1 (hu r hr) ((hu r hr).trans (bound r hr)) (bound r hr)) kr

theorem zero : zeroSpec := by
  intro s t k ω u hw h
  obtain ⟨v, ac, vs, hv, dv⟩ := upper hw h
  have z := OsgoodScalar.forward h.1 hw h.2.1 h.2.2.1 ac (fun r hr => (hv r hr).1) vs dv
  exact fun r hr => le_antisymm ((hv r hr).2.trans (z r hr).le) (h.2.2.2.2.1 r hr)

theorem estimate : estimateSpec := by
  intro s t a k ω u G hw h ha dG
  have pos := hw.2.2.2.1
  have sm : ContDiffOn ℝ 1 G (Ioi 0) := by
    rw [contDiffOn_one_iff_derivWithin isOpen_Ioi.uniqueDiffOn]
    refine ⟨fun x hx => (dG x hx).differentiableAt.differentiableWithinAt, ?_⟩
    have c : ContinuousOn (fun x => 1 / ω x) (Ioi 0) :=
      continuousOn_const.div (hw.1.mono Ioi_subset_Ici_self) fun x hx => (pos x hx).ne'
    exact c.congr fun x hx => (dG x hx).hasDerivWithinAt.derivWithin
      (isOpen_Ioi.uniqueDiffOn x hx)
  have mono : StrictMonoOn G (Ioi 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioi _) sm.continuousOn
    intro x hx
    rw [(dG x (interior_subset hx)).deriv]
    exact one_div_pos.mpr (pos x (interior_subset hx))
  refine ⟨mono, ?_⟩
  intro b hb eb
  obtain ⟨v, ac, vs, hv, dv⟩ := upper hw h
  have vp (r) (hr : r ∈ Icc s t) := ha.trans_le (hv r hr).1
  have st := h.1
  obtain ⟨w, dw, pw⟩ := ACVector.ac_recovery (ACRules.smoothComp ac (g := G)
    (fun r hr => sm.contDiffAt (Ioi_mem_nhds (vp r (by rwa [uIcc_of_le st] at hr)))))
  obtain ⟨z, dz, _⟩ := ACVector.ac_recovery ac
  rw [uIcc_of_le st] at dw pw dz
  have bound : w ≤ᵐ[volume.restrict (Icc s t)] k := by
    filter_upwards [dw, dz, dv, ae_restrict_mem measurableSet_Icc] with r wr zr dr hr
    rw [wr.unique ((dG _ (vp r hr)).comp r zr), ← zr.deriv, one_div, inv_mul_eq_div]
    exact (div_le_iff₀ (pos _ (vp r hr))).mpr dr
  obtain ⟨iw, ew⟩ := pw s (left_mem_Icc.mpr st) t (right_mem_Icc.mpr st)
  have less := intervalIntegral.integral_mono_ae_restrict st iw
    ((intervalIntegrable_iff_integrableOn_Icc_of_le st).mpr h.2.1) bound
  refine (hv t (right_mem_Icc.mpr st)).2.trans
    ((mono.le_iff_le (vp t (right_mem_Icc.mpr st)) hb).mp ?_)
  simp only [Function.comp_apply, vs] at ew
  rw [ew, eb]
  exact add_le_add_right less _

private theorem logContinuous : Continuous logMod := by
  have c : Continuous (fun x : ℝ => min x 1) := continuous_id.min continuous_const
  exact c.sub (continuous_mul_log.comp c)

private theorem logPositive (x : ℝ) (hx : 0 < x) : 0 < logMod x := by
  have p := lt_min hx zero_lt_one
  exact sub_pos.mpr ((mul_nonpos_of_nonneg_of_nonpos p.le
    (log_nonpos p.le (min_le_right _ _))).trans_lt p)

private theorem invContinuous : ContinuousOn (fun x => 1 / logMod x) (Ioi 0) :=
  continuousOn_const.div logContinuous.continuousOn fun x hx => (logPositive x hx).ne'

private theorem invInt {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    IntervalIntegrable (fun r => 1 / logMod r) volume x y :=
  (invContinuous.mono (show uIcc x y ⊆ Ioi 0 from
    fun _ hr => (lt_min hx hy).trans_le hr.1)).intervalIntegrable

private theorem primDeriv (x : ℝ) (hx : 0 < x) :
    HasDerivAt logPrim (1 / logMod x) x := by
  have c : ∀ r ∈ Ioi (0 : ℝ), ContinuousAt (fun z => 1 / logMod z) r :=
    fun r hr => invContinuous.continuousAt (Ioi_mem_nhds hr)
  exact intervalIntegral.integral_hasDerivAt_right (invInt zero_lt_one hx)
    (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioi c x hx) (c x hx)

private theorem primValue (x : ℝ) (hx : 0 < x) (h : x ≤ 1) :
    logPrim x = -log (1 - log x) := by
  have d : ∀ r ∈ uIcc 1 x, HasDerivAt (fun z => -log (1 - log z)) (1 / logMod r) r := by
    rw [uIcc_comm, uIcc_of_le h]
    intro r hr
    have p := hx.trans_le hr.1
    have q : 0 < 1 - log r := sub_pos.mpr ((log_nonpos p.le hr.2).trans_lt zero_lt_one)
    convert (((hasDerivAt_log p.ne').const_sub 1).log q.ne').neg using 1
    rw [logMod, min_eq_left hr.2]
    rw [show r - r * log r = r * (1 - log r) by ring]
    simp [div_eq_mul_inv, mul_comm]
  unfold logPrim
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d (invInt zero_lt_one hx)]
  simp

theorem exampleFacts : exampleFactsSpec := by
  refine ⟨⟨logContinuous.continuousOn, ?_, by simp [logMod], logPositive, ?_⟩,
    primDeriv, ?_, fun x hx => by simp [logMod, min_eq_right hx.le]⟩
  · have m : MonotoneOn (fun x : ℝ => x - x * log x) (Icc 0 1) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x => -log x) (convex_Icc ..)
        (continuous_id.sub continuous_mul_log).continuousOn
      · rw [interior_Icc]
        intro x hx
        have d := (hasDerivAt_id' x).sub (hasDerivAt_mul_log hx.1.ne')
        rw [show (1 : ℝ) - (log x + 1) = -log x by ring] at d
        exact d.hasDerivWithinAt
      · rw [interior_Icc]
        exact fun x hx => neg_nonneg.mpr (log_nonpos hx.1.le hx.2.le)
    intro x hx y hy h
    exact m ⟨le_min hx zero_le_one, min_le_right _ _⟩
      ⟨le_min hy zero_le_one, min_le_right _ _⟩ (min_le_min_right 1 h)
  · intro b hb
    have L : Tendsto (fun x => 1 - log x) (𝓝[>] (0 : ℝ)) atTop := by
      simp only [sub_eq_add_neg]
      exact tendsto_atTop_add_const_left _ _ (tendsto_neg_atBot_atTop.comp tendsto_log_nhdsGT_zero)
    apply (tendsto_atTop_add_const_left _ (logPrim b) (tendsto_log_atTop.comp L)).congr'
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)]
      with x hx h
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := logPrim)
      (fun r hr => primDeriv r ((lt_min (show 0 < x from hx) hb).trans_le hr.1)) (invInt hx hb),
      primValue x hx (le_of_lt h), sub_neg_eq_add]
    rfl
  · intro x hx h
    rw [log_div (exp_pos _).ne' hx.ne', log_exp, primValue x hx h]
    simp [logMod, min_eq_left h, mul_sub]

theorem logarithmic : logarithmicSpec := by
  intro s t a k u h ha ha1 b hb
  have pb : 0 < b := mul_pos (exp_pos _) (rpow_pos_of_pos (div_pos ha (exp_pos _)) _)
  refine (estimate exampleFacts.1 h ha exampleFacts.2.1).2 b pb ?_
  let K := ∫ r in s..t, k r
  have q : 0 < 1 - log a := sub_pos.mpr ((log_nonpos ha.le ha1).trans_lt zero_lt_one)
  have eq : 1 - log b = exp (-K) * (1 - log a) := by
    unfold b
    rw [log_mul (exp_pos _).ne' (rpow_pos_of_pos (div_pos ha (exp_pos _)) _).ne',
      log_rpow (div_pos ha (exp_pos _)), log_div ha.ne' (exp_pos _).ne', log_exp]
    unfold K
    ring
  rw [primValue b pb hb, primValue a ha ha1, eq, log_mul (exp_pos _).ne' q.ne', log_exp]
  unfold K
  ring

end FourVolumes.EQ02.Bihari
