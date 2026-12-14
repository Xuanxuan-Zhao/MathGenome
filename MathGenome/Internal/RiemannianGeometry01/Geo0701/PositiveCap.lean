import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.PositiveCap
import MathGenome.Internal.RiemannianGeometry01.Geo0701.LipschitzSobolev
import MathGenome.Internal.LinearPDE.P201.Common.InteriorTesting
import MathGenome.Internal.LinearPDE.P201.Common.SmoothFlux
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

noncomputable section

open MeasureTheory Set Metric TopologicalSpace Filter Function
open scoped ContDiff InnerProductSpace Topology

namespace Geo0701.PositiveCap

open P201Specs P201Specs.InteriorH2

private theorem smoothDerivativeOn {n : ℕ} (hn : 1 ≤ n) (B : Domain n)
    (hB : IsCompact (closure (B : Set (Space n)))) {w : Space n → ℝ}
    (hw : ContDiff ℝ 1 w) (v : H ℝ B 1)
    (hv : (hUnderlying B 1 v : Space n → ℝ) =ᵐ[domainMeasure B] w)
    (j : Fin n) :
    (hFirstDerivative v j : Space n → ℝ) =ᵐ[domainMeasure B]
      fun x => fderiv ℝ w x (coordinate n j) := by
  let Ω : Domain n := ⊤
  have hrel : RelativelyCompactIn B Ω := ⟨hB, subset_univ _⟩
  have hloc : LocallyLipschitzOn (Ω : Set (Space n)) w :=
    hw.locallyLipschitz.locallyLipschitzOn
  exact (LipschitzSobolev.weakDerivatives hn Ω w hloc B hrel j).2 v hv

/-- Integration of a weak coordinate derivative vanishes on the full H¹₀ closure. -/
private theorem integral_zero_boundary_derivative {n : ℕ} (hn : 1 ≤ n)
    (B : Domain n) (hB : IsCompact (closure (B : Set (Space n))))
    (v : H ℝ B 1) (hv : v ∈ hZeroSubmodule ℝ B) (j : Fin n) :
    (∫ x, hFirstDerivative v j x ∂domainMeasure B) = 0 := by
  let : IsFiniteMeasure (domainMeasure B) :=
    ⟨by
      rw [domainMeasure, Measure.restrict_apply_univ]
      exact (measure_mono subset_closure).trans_lt (hB.measure_lt_top (μ := volume))⟩
  let one : Lp ℝ B 2 := (memLp_const (1 : ℝ)).toLp (fun _ => 1)
  let L := (innerSL ℝ one).comp (P201.InteriorTesting.firstDerivativeMap B j)
  have hL (a : H ℝ B 1) : L a = ∫ x, hFirstDerivative a j x ∂domainMeasure B := by
    change innerSL ℝ one (P201.InteriorTesting.firstDerivativeMap B j a) = _
    rw [P201.InteriorTesting.firstDerivativeMap_apply, innerSL_apply_apply, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(memLp_const (μ := domainMeasure B) (p := 2) (1 : ℝ)).coeFn_toLp] with x hx
    change one x = 1 at hx
    rw [RCLike.inner_apply, hx]
    simp
  rw [← hL]
  apply closure_minimal _ (isClosed_eq L.continuous continuous_const) hv
  intro a ha
  change ∃ φ : Test ℝ B, P102.U4.testToDomainLp B 2 φ = hUnderlying B 1 a at ha
  obtain ⟨φ, hφ⟩ := ha
  have hae : (hUnderlying B 1 a : Space n → ℝ) =ᵐ[domainMeasure B] φ := by
    rw [← hφ]
    exact (φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport).coeFn_toLp
  rw [Set.mem_ofPred_eq, hL, integral_congr_ae
    (smoothDerivativeOn hn B hB (φ.contDiff.of_le (by simp)) a hae j)]
  change (∫ x in (B : Set (Space n)), fderiv ℝ φ x (coordinate n j)) = 0
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
    have hout : x ∉ tsupport (φ : Space n → ℝ) := fun h => hx (φ.tsupport_subset h)
    simp [fderiv_of_notMem_tsupport (𝕜 := ℝ) hout])]
  exact P201.SmoothFlux.integral_fderiv_eq_zero φ
    (φ.contDiff.of_le (by simp)) φ.hasCompactSupport _

private theorem integral_classical_direction_zero {n : ℕ} (hn : 1 ≤ n)
    (B : Domain n) (hB : IsCompact (closure (B : Set (Space n)))) {w : Space n → ℝ}
    (hw : ContDiff ℝ 1 w) (v : H ℝ B 1)
    (hv : (hUnderlying B 1 v : Space n → ℝ) =ᵐ[domainMeasure B] w)
    (hv0 : v ∈ hZeroSubmodule ℝ B) (e : Space n) :
    (∫ x, fderiv ℝ w x e ∂domainMeasure B) = 0 := by
  have hzero (j : Fin n) : (∫ x, fderiv ℝ w x (coordinate n j) ∂domainMeasure B) = 0 :=
    (integral_congr_ae (smoothDerivativeOn hn B hB hw v hv j)).symm.trans
      (integral_zero_boundary_derivative hn B hB v hv0 j)
  have hi (j : Fin n) : Integrable (fun x => e j * fderiv ℝ w x (coordinate n j))
      (domainMeasure B) :=
    ((continuous_const.mul ((hw.continuous_fderiv one_ne_zero).clm_apply
      continuous_const)).continuousOn.integrableOn_compact (μ := volume) hB).mono_set
      subset_closure
  simp_rw [P102.U4.BiLipschitzChart.differential_coordinates ℝ (fderiv ℝ w _) e, smul_eq_mul]
  rw [integral_finsetSum _ (fun j _ => hi j)]
  simp only [integral_const_mul, hzero, mul_zero, Finset.sum_const_zero]

private theorem ramp_deriv_pos {t : ℝ} (ht : 0 < t) : 0 < deriv expNegInvGlue t := by
  have heq : expNegInvGlue =ᶠ[𝓝 t] fun s => Real.exp (-s⁻¹) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    simp [expNegInvGlue, not_le.mpr (mem_Ioi.mp hs)]
  have hd := (((hasDerivAt_id t).inv ht.ne').neg.exp).congr_of_eventuallyEq heq
  rw [hd.deriv]
  exact mul_pos (Real.exp_pos _) (neg_pos.mpr (div_neg_of_neg_of_pos (by norm_num)
    (sq_pos_of_pos ht)))

theorem existsPositiveCap : PositiveCapSpecs.existsPositiveCapStatement := by
  intro n hn z y r hr hy u hu hu0 huy
  have hyc : y ∈ closedBall z r := mem_closedBall.mpr hy.le
  have ha : 0 < u y / 2 := half_pos huy
  obtain ⟨δ, hδ, hnear⟩ := Metric.mem_nhdsWithin_iff.mp
    (hu y hyc (Ioi_mem_nhds (half_lt_self huy)))
  let e := y - z
  let l : Space n →L[ℝ] ℝ := innerSL ℝ e
  let p : Space n → ℝ := fun x => δ ^ 2 / 2 + l (x - y)
  let A := u y / 2
  let w : Space n → ℝ := fun x => A * expNegInvGlue (p x)
  have hp : ContDiff ℝ ∞ p :=
    contDiff_const.add (l.contDiff.comp (contDiff_id.sub contDiff_const))
  have hw : ContDiff ℝ ∞ w := contDiff_const.mul (expNegInvGlue.contDiff.comp hp)
  have hw_le (x : Space n) (hx : x ∈ closedBall z r) : 0 ≤ w x ∧ w x ≤ u x := by
    refine ⟨mul_nonneg ha.le (expNegInvGlue.nonneg _), ?_⟩
    by_cases hd : x ∈ ball y δ
    · have hlow : A < u x := hnear ⟨hd, hx⟩
      have hglue : expNegInvGlue (p x) ≤ 1 := by
        unfold expNegInvGlue
        split
        · exact zero_le_one
        · exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr
            (inv_nonneg.mpr (le_of_lt (lt_of_not_ge ‹¬ p x ≤ 0›))))
      exact (mul_le_of_le_one_right ha.le hglue).trans hlow.le
    · -- The supporting hyperplane estimate puts the positive cap inside the δ-ball.
      have hδx : δ ≤ ‖x - y‖ := le_of_not_gt (by simpa [ball, dist_eq_norm] using hd)
      have hnorm : ‖x - y + e‖ ≤ ‖e‖ := by
        have hh := mem_closedBall.mp hx
        rw [dist_eq_norm] at hh hy
        simpa [e, sub_add_sub_cancel, hy] using hh
      have hs := norm_add_sq_real (x - y) e
      have hsq : ‖x - y + e‖ ^ 2 ≤ ‖e‖ ^ 2 := by gcongr
      have hsq' : δ ^ 2 ≤ ‖x - y‖ ^ 2 := by gcongr
      have hpp : p x ≤ 0 := by
        change δ ^ 2 / 2 + innerSL ℝ e (x - y) ≤ 0
        rw [innerSL_apply_apply, real_inner_comm (x - y) e]
        linarith
      simpa [w, expNegInvGlue.zero_of_nonpos hpp] using hu0 x hx
  let B : Domain n := ⟨ball z r, isOpen_ball⟩
  have hclosure : closure (B : Set (Space n)) = closedBall z r := closure_ball z hr.ne'
  have hB : IsCompact (closure (B : Set (Space n))) := hclosure ▸ isCompact_closedBall z r
  have hw1 : ContDiff ℝ 1 w := hw.of_le (by simp)
  let Ω : Domain n := ⊤
  obtain ⟨v, hv⟩ := LipschitzSobolev.locallyH1 hn Ω w
    hw1.locallyLipschitz.locallyLipschitzOn B ⟨hB, subset_univ _⟩
  refine ⟨w, univ, isOpen_univ, subset_univ _, hw.contDiffOn, hw_le, v, hv, ?_⟩
  intro hv0
  have hdp (x : Space n) : HasFDerivAt p l x :=
    (l.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const y)).const_add _
  have hdw (x : Space n) :
      fderiv ℝ w x e = A * deriv expNegInvGlue (p x) * ‖e‖ ^ 2 := by
    have hglue : DifferentiableAt ℝ expNegInvGlue (p x) :=
      ContDiff.differentiable_one expNegInvGlue.contDiff (p x)
    have hd := (hglue.hasDerivAt.comp_hasFDerivAt x (hdp x)).const_mul A
    rw [show fderiv ℝ w x = _ from hd.fderiv]
    simp [l, innerSL_apply_apply, mul_assoc]
  let f : Space n → ℝ := fun x => fderiv ℝ w x e
  have hf : Continuous f := (hw1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hf0 (x : Space n) : 0 ≤ f x := by
    change 0 ≤ fderiv ℝ w x e
    rw [hdw]
    exact mul_nonneg (mul_nonneg ha.le expNegInvGlue.monotone.deriv_nonneg) (sq_nonneg _)
  have hey : ‖e‖ = r := by simpa [e, dist_eq_norm] using hy
  have hfy : 0 < f y := by
    change 0 < fderiv ℝ w y e
    rw [hdw, hey]
    have hpy : 0 < p y := by
      simpa [p] using (half_pos (sq_pos_of_pos hδ))
    exact mul_pos (mul_pos ha (ramp_deriv_pos hpy)) (sq_pos_of_pos hr)
  have hfi : IntegrableOn f (B : Set (Space n)) volume :=
    (hf.continuousOn.integrableOn_compact (μ := volume) hB).mono_set subset_closure
  have hnonempty : (support f ∩ (B : Set (Space n))).Nonempty :=
    (mem_closure_iff_nhds.mp (hclosure.symm ▸ hyc))
      (support f) (hf.isOpen_support.mem_nhds hfy.ne')
  have hpos : 0 < ∫ x, f x ∂domainMeasure B :=
    (setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall hf0) hfi).mpr
      ((hf.isOpen_support.inter B.isOpen).measure_pos volume hnonempty)
  exact hpos.ne' (integral_classical_direction_zero hn B hB hw1 v hv hv0 e)

end Geo0701.PositiveCap
