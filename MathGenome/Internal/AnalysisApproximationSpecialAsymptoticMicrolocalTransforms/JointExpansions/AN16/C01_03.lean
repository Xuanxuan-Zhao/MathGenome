import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.C01_03
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.OrdinaryLaplace
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.LaplaceInterior
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.ComplexPrimitive
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace JointExpansions.AN16

variable {f : ℝ → ℂ} {s₀ : ℂ}

private lemma absLimit {s : ℂ}
    (h : Integrable (fun t : ℝ => Complex.exp (-s*t) * f t) halfLine) :
    Tendsto (laplacePartial f s) atTop (𝓝 (laplace f s)) :=
  intervalIntegral_tendsto_integral_Ioi 0 h tendsto_id

theorem absoluteToOrdinary : Expected.absoluteToOrdinary := by
  intro f s h
  have e : (fun t : ℝ => Real.exp (s.re*t) • laplaceWeight s.re f t) = f := by
    ext1 t
    rw [laplaceWeight, smul_smul, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_smul]
  have hm : AEStronglyMeasurable f halfLine := e ▸
    (show Measurable (fun t : ℝ => Real.exp (s.re*t)) by
      fun_prop).aestronglyMeasurable.smul h.aestronglyMeasurable
  have hi : InitialIntegrable f := by
    intro R hR
    have hw : IntegrableOn (laplaceWeight s.re f) (Icc 0 R) := by
      rw [integrableOn_Icc_iff_integrableOn_Ioc]
      exact (show IntegrableOn (laplaceWeight s.re f) (Ioi 0) volume from h).mono_set Ioc_subset_Ioi_self
    have hu := (intervalIntegrable_iff_integrableOn_Icc_of_le hR.le).mpr hw
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hR.le).mp
    exact e ▸ hu.continuousOn_smul (show ContinuousOn (fun t : ℝ => Real.exp (s.re*t))
      (uIcc 0 R) by fun_prop)
  have hh : HasOrdinaryLaplace f s (laplace f s) := by
    refine ⟨hi, absLimit (h.mono ((show Measurable (fun t : ℝ => Complex.exp (-s*t)) by
      fun_prop).aestronglyMeasurable.mul hm) ?_)⟩
    filter_upwards with t
    simp [laplaceWeight, Complex.norm_exp]
  exact ⟨hh, ordinaryLaplace_eq _ _ _ hh⟩

private lemma weightedInitial (hi : InitialIntegrable f) (s : ℂ) {R : ℝ} (hR : 0 < R) :
    IntervalIntegrable (fun t : ℝ => Complex.exp (-s*t) * f t) volume 0 R :=
  ((intervalIntegrable_iff_integrableOn_Icc_of_le hR.le).mpr
    (hi R hR)).continuousOn_mul (by fun_prop)

private lemma partialParts (hi : InitialIntegrable f) (s₀ s : ℂ) {R : ℝ} (hR : 0 < R) :
    laplacePartial f s R = Complex.exp (-(s-s₀)*R) * laplacePartial f s₀ R +
      (s-s₀) * laplacePartial (laplacePartial f s₀) (s-s₀) R := by
  obtain ⟨ha, _, hd⟩ := complexPrimitive (weightedInitial hi s₀ hR) left_mem_uIcc
  let w := s-s₀
  let G := fun t : ℝ => Complex.exp (-w*t)
  have hg : ContDiff ℝ 1 G := by
    change ContDiff ℝ 1 (fun t => Complex.exp (-w * Complex.ofRealCLM t))
    fun_prop
  have dg (t : ℝ) : HasDerivAt G (-w * G t) t := by
    simpa [G, mul_comm] using ((Complex.ofRealCLM.hasDerivAt.const_mul (-w)).cexp)
  have H := complexIntegrationByParts ha hg.contDiffOn.absolutelyContinuousOnInterval hd
    (g := fun t => -w * G t) (Eventually.of_forall dg)
  have e (t : ℝ) : G t * (Complex.exp (-s₀*t) * f t) = Complex.exp (-s*t) * f t := by
    unfold G w
    rw [← mul_assoc, ← Complex.exp_add]
    ring_nf
  simp_rw [e, mul_assoc (-w)] at H
  rw [intervalIntegral.integral_const_mul] at H
  rw [neg_mul, sub_neg_eq_add] at H
  simpa [laplacePartial, G, w] using H

private lemma partialInterior (h : OrdinaryConvergent f s₀) :
    laplaceAbscissa (laplacePartial f s₀) ≤ 0 ∧
    DifferentiableOn ℂ (laplace (laplacePartial f s₀)) {w | 0 < w.re} ∧
    ∀ w : ℂ, 0 < w.re →
      Integrable (fun t : ℝ => Complex.exp (-w*t) * laplacePartial f s₀ t) halfLine := by
  obtain ⟨L, hi, ht⟩ := h
  let A := laplacePartial f s₀
  have hc (R : ℝ) (hR : 0 < R) : ContinuousOn A (Icc 0 R) := by
    rw [← uIcc_of_le hR.le]
    exact (complexPrimitive (weightedInitial hi s₀ hR) left_mem_uIcc).2.1
  have hm : AEStronglyMeasurable A halfLine := by
    apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
    intro t ht
    change 0 < t at ht
    exact ((hc (t+1) (by linarith)).continuousAt
      (Icc_mem_nhds ht (by linarith))).continuousWithinAt
  obtain ⟨R, hR⟩ := eventually_atTop.1
    ((ht.norm.eventually (gt_mem_nhds (show ‖L‖ < ‖L‖+1 by linarith))).and
      (eventually_gt_atTop 0))
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hc R (hR R le_rfl).2)
  have hb (t : ℝ) (ht : 0 < t) : ‖A t‖ ≤ max C (‖L‖+1) := by
    rcases le_total t R with h | h
    · exact le_max_of_le_left (hC t ⟨ht.le,h⟩)
    · exact le_max_of_le_right (hR t h).1.le
  have hw (c : ℝ) (hc : 0 < c) : Integrable (laplaceWeight c A) halfLine := by
    have he : Integrable (fun t => Real.exp (-c*t)) halfLine :=
      integrableOn_exp_mul_Ioi (neg_neg_of_pos hc) 0
    refine (he.mul_const (max C (‖L‖+1))).mono'
      (he.aestronglyMeasurable.smul hm) ?_
    filter_upwards [show ∀ᵐ t ∂halfLine, 0 < t from ae_restrict_mem measurableSet_Ioi] with t ht
    simp only [laplaceWeight, norm_smul, Real.norm_eq_abs, Real.abs_exp]
    exact mul_le_mul_of_nonneg_left (hb t ht) (Real.exp_pos _).le
  have ha : laplaceAbscissa A ≤ 0 := by
    by_contra! h
    obtain ⟨c, hc, hc'⟩ := EReal.exists_between_coe_real h
    exact hc'.not_ge (sInf_le (show (c : EReal) ∈
      (fun x : ℝ => (x : EReal)) '' {x | Integrable (laplaceWeight x A) halfLine} from
      ⟨c, hw c (by simpa using hc), rfl⟩))
  have H := laplaceInterior A hm ((hc 1 zero_lt_one).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
  have sub : {w : ℂ | 0 < w.re} ⊆ {w | laplaceAbscissa A < w.re} :=
    fun w hw => ha.trans_lt (by simpa using (show 0 < w.re from hw))
  refine ⟨ha, H.2.2.1.mono sub, fun w hw => ?_⟩
  simpa using (H.2.2.2 0 w (sub hw)).1

theorem ordinaryFromPoint : Expected.ordinaryFromPoint := by
  intro f s₀ h
  obtain ⟨_, hd, hi⟩ := partialInterior h
  have hw (s : ℂ) (hs : s₀.re < s.re) : 0 < (s-s₀).re := by
    rwa [Complex.sub_re, sub_pos]
  constructor
  · intro s hs
    have ha := hi _ (hw s hs)
    have H : HasOrdinaryLaplace f s ((s-s₀) * laplace (laplacePartial f s₀) (s-s₀)) := by
      obtain ⟨L, hf, ht⟩ := h
      refine ⟨hf, ?_⟩
      have hn : (-(s-s₀)).re < 0 := by rw [Complex.neg_re]; exact neg_neg_of_pos (hw s hs)
      have he : Tendsto (fun t : ℝ => Complex.exp (-(s-s₀)*t)) atTop (𝓝 0) := by
        simpa [Complex.tendsto_exp_nhds_zero_iff] using tendsto_const_nhds.neg_mul_atTop hn tendsto_id
      have H := (he.mul ht).add ((absLimit ha).const_mul (s-s₀))
      rw [zero_mul, zero_add] at H
      exact H.congr' ((eventually_gt_atTop 0).mono fun R hR => (partialParts hf s₀ s hR).symm)
    exact ⟨ha, H, ordinaryLaplace_eq _ _ _ H⟩
  · have d : DifferentiableOn ℂ (fun s => s-s₀) {s : ℂ | s₀.re < s.re} := by fun_prop
    exact d.mul (hd.comp d hw)

theorem ordinaryInterior : Expected.ordinaryInterior := by
  intro f
  have lower (s : ℂ) (h : OrdinaryConvergent f s) : ordinaryAbscissa f ≤ s.re :=
    sInf_le (show (s.re : EReal) ∈ (fun z : ℂ => (z.re : EReal)) ''
      {z | OrdinaryConvergent f z} from ⟨s, h, rfl⟩)
  have point (s : ℂ) (hs : ordinaryAbscissa f < s.re) :
      ∃ z : ℂ, OrdinaryConvergent f z ∧ z.re < s.re := by
    obtain ⟨_, ⟨z, hz, rfl⟩, hlt⟩ := sInf_lt_iff.mp hs
    exact ⟨z, hz, EReal.coe_lt_coe_iff.mp hlt⟩
  refine ⟨?_, ?_, fun s hs h => hs.not_ge (lower s h), ?_⟩
  · apply le_sInf
    rintro _ ⟨c, hc, rfl⟩
    exact lower (c : ℂ) ⟨_, (absoluteToOrdinary f c hc).1⟩
  · intro s hs
    obtain ⟨z, hz, hlt⟩ := point s hs
    exact ⟨_, ((ordinaryFromPoint f z hz).1 s hlt).2.1⟩
  · intro s hs
    obtain ⟨z, hz, hlt⟩ := point s hs
    obtain ⟨he, hd⟩ := ordinaryFromPoint f z hz
    have hn : {u : ℂ | z.re < u.re} ∈ 𝓝 s :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hlt
    apply DifferentiableAt.differentiableWithinAt
    apply (hd.differentiableAt hn).congr_of_eventuallyEq
    filter_upwards [hn] with u hu
    exact (he u hu).2.2

end JointExpansions.AN16
