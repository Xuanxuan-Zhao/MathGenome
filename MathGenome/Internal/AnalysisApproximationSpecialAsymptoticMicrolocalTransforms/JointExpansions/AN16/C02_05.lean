import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.C02_05
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.C01_03
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.C01_05
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.C02_02
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Analytic.IsolatedZeros

open MeasureTheory Set Filter Topology
namespace JointExpansions.AN16
open private weightedInitial from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.C01_03
open private small osc from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.LocalWeights

private lemma continuousValue {A : ℝ → ℂ} {x : ℝ} (hx : 0 < x)
    (hc : ∀ R : ℝ, 0 < R → ContinuousOn A (Icc 0 R)) :
    HasPositiveLebesgueValue A x (A x) := by
  have hi (r : ℝ) (hr : 0 < r) (hrx : r ≤ x) :
      IntegrableOn A (Icc (x-r) (x+r)) :=
    (hc (x+r) (by positivity)).integrableOn_Icc.mono_set
      (Icc_subset_Icc (sub_nonneg.mpr hrx) le_rfl)
  have ha := (hc (x+1) (by positivity)).continuousAt (Icc_mem_nhds hx (by linarith))
  refine ⟨hx, ⟨x,hx,hi x hx le_rfl⟩, Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  have h := Metric.tendsto_nhds.mp ha (ε/2) (by positivity)
  filter_upwards [small h, self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hx)] with r H hr hrx
  change 0 < r at hr
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg
    (integral_nonneg fun _ => norm_nonneg _) (by positivity))]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply (div_le_iff₀ (by positivity : 0 < 2*r)).mpr
  have b := setIntegral_mono_on (osc (hi r hr (le_of_lt hrx)) (A x))
    (integrableOn_const (C := ε/2) measure_Icc_lt_top.ne) measurableSet_Icc
    (fun y hy => by simpa only [dist_eq_norm] using (H y hy).le)
  simpa only [setIntegral_const, Real.volume_real_Icc, show x+r-(x-r) = 2*r by ring,
    max_eq_left (by positivity : 0 ≤ 2*r), smul_eq_mul, mul_comm (ε/2)] using b

private lemma partialDerivative {f : ℝ → ℂ} (hi : InitialIntegrable f) (s : ℂ) :
    ∀ᵐ (t : ℝ) ∂halfLine, HasDerivAt (laplacePartial f s) (Complex.exp (-s*t) * f t) t := by
  have h (n : ℕ) : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Icc 0 (n+1 : ℝ) →
      HasDerivAt (laplacePartial f s) (Complex.exp (-s*t) * f t) t := by
    rw [← ae_restrict_iff' measurableSet_Icc, ← uIcc_of_le (by positivity : (0:ℝ) ≤ n+1)]
    exact (complexPrimitive (weightedInitial hi s (by positivity)) left_mem_uIcc).2.2
  apply (ae_restrict_iff' measurableSet_Ioi).mpr
  filter_upwards [ae_all_iff.mpr h] with t ht
  intro ht'
  obtain ⟨n,hn⟩ := exists_nat_gt t
  exact ht n ⟨(mem_Ioi.mp ht').le, by linarith⟩

theorem ordinaryRecovery : Expected.ordinaryRecovery := by
  intro f s h
  let A := laplacePartial f s
  obtain ⟨L,hi,hl⟩ := h
  have hc (R : ℝ) (hr : 0 < R) : ContinuousOn A (Icc 0 R) := by
    rw [← uIcc_of_le hr.le]
    exact (complexPrimitive (weightedInitial hi s hr) left_mem_uIcc).2.1
  have hp (w : ℂ) (hw : 0 < w.re) :=
    (ordinaryFromPoint f s ⟨L,hi,hl⟩).1 (s+w) (by simp [hw])
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨R,hR⟩ := eventually_atTop.mp
      ((hl.norm.eventually (gt_mem_nhds (show ‖L‖ < ‖L‖+1 by linarith))).and
        (eventually_gt_atTop 0))
    obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (hc R (hR R le_rfl).2)
    refine ⟨max B (‖L‖+1), fun t ht => ?_⟩
    rcases le_total t R with htR|htR
    · exact le_max_of_le_left (hB t ⟨ht,htR⟩)
    · exact le_max_of_le_right (hR t htR).1.le
  · intro w hw
    obtain ⟨_, hconv, he⟩ := hp w hw
    refine ⟨⟨_,hconv⟩, ?_⟩
    have hn : w ≠ 0 := fun e => by simp [e] at hw
    rw [he, add_sub_cancel_left, mul_div_cancel_left₀ _ hn]
  · intro c hpos
    have hm : AEStronglyMeasurable A halfLine := by
      apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
      intro t ht
      change 0 < t at ht
      exact ((hc (t+1) (by positivity)).continuousAt
        (Icc_mem_nhds ht (by linarith))).continuousWithinAt
    have hw : Integrable (laplaceWeight c A) halfLine := by
      unfold laplaceWeight
      simpa only [laplaceWeight, A, Complex.real_smul, Complex.ofReal_exp,
        Complex.ofReal_mul, Complex.ofReal_neg, add_sub_cancel_left] using (hp c hpos).1
    have hm' : LaplaceMem c 1 A :=
      ⟨le_rfl, by simp, hm, memLp_one_iff_integrable.mpr hw⟩
    refine ⟨hm', fun t ht => ?_⟩
    exact (((absoluteLines c A).1 hm').1.1 _ (Or.inl rfl)).2.2 t _ (continuousValue ht hc)
  · filter_upwards [partialDerivative hi s] with t ht
    refine ⟨ht.differentiableAt, ?_⟩
    rw [ht.deriv, ← mul_assoc, ← Complex.exp_add, neg_mul, add_neg_cancel,
      Complex.exp_zero, one_mul]

theorem ordinaryUniqueness : Expected.ordinaryUniqueness := by
  intro f g z hf hg he
  obtain ⟨a, ha, haz⟩ := EReal.exists_between_coe_real (max_lt hf hg)
  have af := (max_lt_iff.mp ha).1
  have ag := (max_lt_iff.mp ha).2
  let U := {u : ℂ | a < u.re}
  have ho : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have an (k : ℝ → ℂ) (hk : ordinaryAbscissa k < a) :
      AnalyticOnNhd ℂ (ordinaryLaplace k) U := by
    apply DifferentiableOn.analyticOnNhd _ ho
    exact (ordinaryInterior k).2.2.2.mono fun u hu =>
      hk.trans (EReal.coe_lt_coe_iff.mpr hu)
  have eq := (an f af).eqOn_of_preconnected_of_frequently_eq (an g ag)
    (convex_halfSpace_re_gt a).isPreconnected (show z ∈ U from EReal.coe_lt_coe_iff.mp haz) he
  obtain ⟨_,tf,rf,df⟩ := ordinaryRecovery f a ((ordinaryInterior f).2.1 a af)
  obtain ⟨_,tg,rg,dg⟩ := ordinaryRecovery g a ((ordinaryInterior g).2.1 a ag)
  have line : EqOn (laplace (laplacePartial f a)) (laplace (laplacePartial g a))
      {w : ℂ | 0 < w.re} := by
    intro w hw
    change 0 < w.re at hw
    rw [(tf w hw).2, (tg w hw).2, eq (show (a : ℂ)+w ∈ U by simp [U,hw])]
  have onL : onLine 1 (laplace (laplacePartial f a)) =
      onLine 1 (laplace (laplacePartial g a)) := by
    funext τ
    apply line
    simp
  have ep : EqOn (laplacePartial f a) (laplacePartial g a) (Ioi 0) := by
    intro t ht
    have h := (rf 1 zero_lt_one).2 t ht
    simp only [regularizedLine, onL] at h
    exact tendsto_nhds_unique h ((rg 1 zero_lt_one).2 t ht)
  filter_upwards [df,dg,show ∀ᵐ t ∂halfLine, t ∈ Ioi (0:ℝ) from
    ae_restrict_mem measurableSet_Ioi] with t hf' hg' ht
  have e : laplacePartial f a =ᶠ[𝓝 t] laplacePartial g a :=
    (isOpen_Ioi.eventually_mem ht).mono fun _ h => ep h
  rw [hf'.2, hg'.2, e.deriv_eq]

theorem mellinUniqueness : Expected.mellinUniqueness := by
  intro f g z hf hg he
  let S := fun k : ℝ → ℂ => interior (mellinExponents k)
  let U := Complex.re ⁻¹' (S f ∩ S g)
  have ho : IsOpen U := (isOpen_interior.inter isOpen_interior).preimage Complex.continuous_re
  have cv (k : ℝ → ℂ) : Convex ℝ (S k) :=
    (convex_iff_ordConnected.mpr (mellinStrip.1 k).1).interior
  have cu : Convex ℝ U := ((cv f).inter (cv g)).linear_preimage Complex.reLm
  have af : DifferentiableOn ℂ (mellinTransform f) U :=
    (mellinStrip.1 f).2.1.mono fun _ h => h.1
  have ag : DifferentiableOn ℂ (mellinTransform g) U :=
    (mellinStrip.1 g).2.1.mono fun _ h => h.2
  have eq := (af.analyticOnNhd ho).eqOn_of_preconnected_of_frequently_eq
    (ag.analyticOnNhd ho) cu.isPreconnected (show z ∈ U from ⟨hf,hg⟩) he
  apply ((absoluteLines z.re f).2 (show z.re ∈ mellinExponents f from interior_subset hf)).2 g
    (show z.re ∈ mellinExponents g from interior_subset hg)
  funext τ
  apply eq
  change ((z.re : ℂ) + Complex.I * τ).re ∈ S f ∩ S g
  simpa using (show z.re ∈ S f ∩ S g from ⟨hf,hg⟩)

end JointExpansions.AN16
