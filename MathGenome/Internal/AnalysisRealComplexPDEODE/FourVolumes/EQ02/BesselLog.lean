import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.BesselLog
import MathGenome.Internal.ODEDynamics.D13Unified.Ch09.SingularExamples

noncomputable section
namespace FourVolumes.EQ02.BesselLog
open Specs.D13Unified.Ch09.Indicial Specs.D13Unified.Ch09.Resonance
open Specs.D13Unified.Ch09.SingularExamples Specs.D13Unified.Ch09.Frobenius
open D13Unified.Ch09.SingularExamples D13Unified.Ch09.Frobenius D13Unified.Ch09.Resonance
open scoped Topology

private lemma upper (R : ℝ) (hR : 0 < R) (L : LogBranch R) :
    ∃ a u : ℂ → ℂ, FirstSolution (besselEquation R hR 1) L 1 a ∧
      DifferentiableOn ℂ u (Metric.ball 0 R) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) R, a z = 1 - z^2/8 + z^4 * u z) ∧
      MultiplierEquation (besselEquation R hR 1) 1 a := by
  let E := besselEquation R hR 1
  have hr : AreIndicialRoots E 1 (-1) := by
    simp [AreIndicialRoots, E, pZeroValue, qZeroValue,
      taylorCoefficientValue, besselEquation]
  have hn := larger_root_nonresonant E 1 (-1) 2 hr (by norm_num)
  have hroot : indicialValue E 1 = 0 := by simp [E, bessel_indicial]
  obtain ⟨c, ⟨hc, hd, hy⟩, _⟩ := frobenius E L 1 hroot hn
  have ce : c = besselCoefficients 1 := coefficientSequence_unique E 1 hn hc
    (by simpa using bessel_recurrence (ν := 1) (by norm_num) R hR)
  let t := fun n => c (n+4)
  have ht : ∀ z ∈ Metric.ball (0 : ℂ) R, Summable (fun n => ‖t n * z ^ n‖) := by
    intro z hz
    by_cases h : z = 0
    · subst z
      exact summable_of_ne_finset_zero (s := {0}) (by intro n hn'; simp only [Finset.mem_singleton] at hn'; simp [zero_pow hn'])
    have hs := (hd.2.2.2 z hz).1
    have hs' := ((summable_nat_add_iff 4).mpr hs).div_const ‖z^4‖
    simpa only [pow_add, ← mul_assoc, norm_mul, mul_div_cancel_right₀ _
      (norm_ne_zero_iff.mpr (pow_ne_zero 4 h)), t] using hs'
  refine ⟨series c, series t, ⟨hd.1, hd.2.2.1, hy⟩, scalarSeries_holomorphic t ht,
    ?_, coefficientSeries_multiplierEquation E 1 hroot hc⟩
  intro z hz
  have hs := (hd.2.2.2 z hz).2.1.summable
  unfold series
  rw [hs.sum_add_tsum_nat_add 4 |>.symm, ← tsum_mul_left]
  have h2 : c 2 = -1/8 := by
    rw [ce, show 2 = 2 * 1 from rfl, besselCoefficients_even]
    have h := besselCoefficient_step (ν := 1) (by norm_num) 0
    norm_num at h
    linear_combination h / 8
  have h1 : c 1 = 0 := by simp [ce, besselCoefficients]
  have h3 : c 3 = 0 := by norm_num [ce, besselCoefficients]
  congr 1
  · simp [Finset.sum_range_succ, hc.1, h1, h2, h3]; ring
  · apply tsum_congr
    intro n
    simp only [t, pow_add]
    ring

private lemma reciprocal {R : ℝ} {a u : ℂ → ℂ}
    (ha : DifferentiableOn ℂ a (Metric.ball 0 R))
    (hu : DifferentiableOn ℂ u (Metric.ball 0 R))
    (he : ∀ z ∈ Metric.ball (0 : ℂ) R, a z = 1 - z^2/8 + z^4 * u z)
    (hn : ∀ z ∈ Metric.ball (0 : ℂ) R, a z ≠ 0) :
    ∃ v : ℂ → ℂ, DifferentiableOn ℂ v (Metric.ball 0 R) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) R, a z ≠ 0 ∧ 1 / a z ^ 2 = 1 + z^2/4 + z^4 * v z := by
  let d := fun z : ℂ => -1/8 + z^2 * u z
  have hd : DifferentiableOn ℂ d (Metric.ball 0 R) :=
    (differentiableOn_const _).add ((differentiableOn_id.pow 2).mul hu)
  refine ⟨fun z => -(2*u z + d z^2 + d z/2 + z^2*d z^2/4) / a z^2,
    (((((hu.const_mul 2).add (hd.pow 2)).add (hd.div_const 2)).add
      (((differentiableOn_id.pow 2).mul (hd.pow 2)).div_const 4)).neg).div
        (ha.pow 2) (fun z hz => pow_ne_zero _ (hn z hz)), ?_⟩
  intro z hz
  refine ⟨hn z hz, ?_⟩
  have h := hn z hz
  field_simp
  rw [he z hz]
  unfold d
  ring

private lemma extendZero {R : ℝ} (hR : 0 < R) (L : LogBranch R) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 R))
    (hz : ∀ z ∈ slitDiscValue R L.angle, f z = 0) :
    Set.EqOn f (fun _ => 0) (Metric.ball 0 R) := by
  obtain ⟨z, h, hz'⟩ := exists_slitDisc_near_zero (besselEquation R hR 1) L hR
  have ho := (D13Unified.Ch09.Indicial.setup.2.2.1 R L.angle hR).1
  exact (hf.analyticOnNhd Metric.isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
    analyticOnNhd_const (convex_ball _ _).isPreconnected hz'
    (Filter.eventually_of_mem (ho.mem_nhds h) hz)

private lemma lowerEq {R : ℝ} (hR : 0 < R) (L : LogBranch R) {b : ℂ → ℂ}
    (hb : DifferentiableOn ℂ b (Metric.ball 0 R))
    (hw : solutionValue (besselEquation R hR 1) L (fun z => powerValue L (-1) z * b z)) :
    b 0 = 0 ∧ ∀ z ∈ Metric.ball (0 : ℂ) R,
      z * deriv (deriv b) z - deriv b z + z * b z = 0 := by
  let F := fun z : ℂ => z * deriv (deriv b) z - deriv b z + z * b z
  have hd := hb.deriv Metric.isOpen_ball
  have hdd := hd.deriv Metric.isOpen_ball
  have hf : DifferentiableOn ℂ F (Metric.ball 0 R) :=
    ((differentiableOn_id.mul hdd).sub hd).add (differentiableOn_id.mul hb)
  have he : Set.EqOn F (fun _ => 0) (Metric.ball 0 R) := by
    apply extendZero hR L hf
    intro z hz
    let E := besselEquation R hR 1
    have hg := D13Unified.Ch09.Indicial.setup.2.2.1 R L.angle hR
    have hn := hg.2.2.2 z hz
    have hp : powerValue L (-1) z ≠ 0 := Complex.exp_ne_zero _
    have h := hw.2.2 z hz
    have db := hb.differentiableAt (Metric.isOpen_ball.mem_nhds (hg.2.2.1 hz))
    erw [(hasDerivAt_deriv_power_mul E L (-1) b hb hz).deriv,
      ((hasDerivAt_branchPower E L (-1) hz).mul db.hasDerivAt).deriv] at h
    simp only [besselEquation, Complex.ofReal_one] at h
    field_simp at h
    unfold F
    apply mul_left_cancel₀ (mul_ne_zero hn hp)
    rw [mul_zero]
    unfold powerValue at h ⊢
    linear_combination h
  refine ⟨?_, fun z hz => he hz⟩
  have hn := Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR : (0 : ℂ) ∈ Metric.ball 0 R)
  have h := (((hasDerivAt_id' (0 : ℂ)).mul (hdd.differentiableAt hn).hasDerivAt).sub
    (hd.differentiableAt hn).hasDerivAt).add
      ((hasDerivAt_id' (0 : ℂ)).mul (hb.differentiableAt hn).hasDerivAt)
  have eq : (fun _ : ℂ => (0 : ℂ)) =ᶠ[𝓝 0] F :=
    Filter.eventually_of_mem hn fun z hz => (he hz).symm
  simpa using (h.congr_of_eventuallyEq eq).unique (hasDerivAt_const 0 (0 : ℂ))

private lemma obstruction {R : ℝ} (hR : 0 < R) (L : LogBranch R) {a b : ℂ → ℂ}
    (ha : DifferentiableOn ℂ a (Metric.ball 0 R))
    (han : ∀ z ∈ Metric.ball (0 : ℂ) R, a z ≠ 0)
    (hae : MultiplierEquation (besselEquation R hR 1) 1 a)
    (hb : DifferentiableOn ℂ b (Metric.ball 0 R))
    (hw : solutionValue (besselEquation R hR 1) L (fun z => powerValue L (-1) z * b z)) :
    b 0 = 0 ∧ ¬ independentValue L (fun z => powerValue L 1 z * a z)
      (fun z => powerValue L (-1) z * b z) := by
  obtain ⟨h0, he⟩ := lowerEq hR L hb hw
  refine ⟨h0, ?_⟩
  let W := fun z : ℂ => z * (a z * deriv b z - deriv a z * b z) - 2 * (a z * b z)
  have da := ha.deriv Metric.isOpen_ball
  have db := hb.deriv Metric.isOpen_ball
  have dW : DifferentiableOn ℂ W (Metric.ball 0 R) :=
    (differentiableOn_id.mul ((ha.mul db).sub (da.mul hb))).sub ((ha.mul hb).const_mul 2)
  have hg := D13Unified.Ch09.Indicial.setup.2.2.1 R L.angle hR
  have hW : Set.EqOn (deriv W) 0 (Metric.ball 0 R) := by
    apply extendZero hR L (dW.deriv Metric.isOpen_ball)
    intro z hz
    have h := hg.2.2.1 hz
    have hm := Metric.isOpen_ball.mem_nhds h
    have A := (ha.differentiableAt hm).hasDerivAt
    have B := (hb.differentiableAt hm).hasDerivAt
    have D := ((hasDerivAt_id' z).mul ((A.mul (db.differentiableAt hm).hasDerivAt).sub
      (((da.differentiableAt hm).hasDerivAt).mul B))).sub ((A.mul B).const_mul 2)
    refine D.deriv.trans ?_
    have H := hae z h
    simp only [besselEquation, Complex.ofReal_one] at H
    apply mul_left_cancel₀ (hg.2.2.2 z hz)
    simp only [Pi.sub_apply, Pi.mul_apply]
    linear_combination z * a z * he z h - b z * H
  have wz (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) R) : W z = 0 := by
    rw [Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball _ _).isPreconnected
      dW hW hz (Metric.mem_ball_self hR)]
    simp [W, h0]
  let q := fun z : ℂ => b z / (z^2 * a z)
  have hq : ∀ z ∈ slitDiscValue R L.angle, HasDerivAt q 0 z := by
    intro z hz
    have h := hg.2.2.1 hz
    have hm := Metric.isOpen_ball.mem_nhds h
    have hn := mul_ne_zero (pow_ne_zero 2 (hg.2.2.2 z hz)) (han z h)
    refine ((hb.differentiableAt hm).hasDerivAt.div
      (((hasDerivAt_id' z).pow 2).mul (ha.differentiableAt hm).hasDerivAt) hn).congr_deriv ?_
    apply div_eq_zero_iff.mpr
    left
    have e := wz z h
    unfold W at e
    norm_num
    linear_combination z * e
  obtain ⟨c, hc⟩ := hg.1.exists_is_const_of_deriv_eq_zero
    hg.2.1.isPathConnected.isConnected.isPreconnected
    (show DifferentiableOn ℂ q _ from fun z hz =>
      (hq z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (hq z hz).deriv)
  intro hi
  apply one_ne_zero (hi (-c) 1 ?_).2
  intro z hz
  have hn := hg.2.2.2 z hz
  have ha' := han z (hg.2.2.1 hz)
  simp only [powerValue, neg_one_mul, Complex.exp_neg, one_mul, L.exp_log z hz, ← hc z hz, q]
  field_simp
  ring

theorem besselLog : Specs.FourVolumes.EQ02.BesselLog.statement := by
  intro R hR L E
  obtain ⟨a, u, ha, hu, he, hm⟩ := upper R hR L
  refine ⟨a, u, ha, hu, he, ?_⟩
  have h0 : (0 : ℂ) ∈ Metric.ball 0 R := Metric.mem_ball_self hR
  have hc : ContinuousAt a 0 := ha.1.continuousOn.continuousAt
    (Metric.isOpen_ball.mem_nhds h0)
  obtain ⟨ε, hε, hn⟩ := Metric.eventually_nhds_iff_ball.mp
    (hc.eventually_ne (by rw [ha.2.1]; exact one_ne_zero))
  let ρ := min ε R / 2
  have hρ : 0 < ρ := half_pos (lt_min hε hR)
  have lt : ρ < min ε R := half_lt_self (lt_min hε hR)
  have hlt : ρ < R := lt.trans_le (min_le_right _ _)
  have sub : Metric.ball (0 : ℂ) ρ ⊆ Metric.ball 0 R := Metric.ball_subset_ball hlt.le
  have han : ∀ z ∈ Metric.ball (0 : ℂ) ρ, a z ≠ 0 :=
    fun z hz => hn z (Metric.ball_subset_ball (lt.le.trans (min_le_left ε R)) hz)
  obtain ⟨v, hv, hex⟩ := reciprocal (ha.1.mono sub) (hu.mono sub)
    (fun z hz => he z (sub hz)) han
  have sc : IsSimplyConnected (Metric.ball (0 : ℂ) ρ) :=
    @SimplyConnectedSpace.ofContractible _ _
      ((convex_ball (0 : ℂ) ρ).contractibleSpace ⟨0, Metric.mem_ball_self hρ⟩)
  obtain ⟨P, _, hP⟩ := D13Unified.Ch09.ReductionOrder.normalized_holomorphic_primitive
    (t₀ := 0) Metric.isOpen_ball sc (differentiableOn_id.mul hv)
  refine ⟨ρ, hρ, hlt, v, P, ?_⟩
  intro D B y V
  have hg := D13Unified.Ch09.Indicial.setup.2.2.1 ρ B.angle hρ
  have hV : ∀ z ∈ slitDiscValue ρ B.angle, HasDerivAt V (1 / (z^3 * a z^2)) z := by
    intro z hz
    have hnz := hg.2.2.2 z hz
    have h := hg.2.2.1 hz
    have hden : 2*z^2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hnz)
    refine ((((hasDerivAt_const z (-1 : ℂ)).div
      (((hasDerivAt_id' z).pow 2).const_mul 2) hden).add (hP z h)).add
        ((hasDerivAt_branchLog D B hz).const_mul (1/4 : ℂ))).congr_deriv ?_
    rw [show 1 / (z^3 * a z^2) = (1 / a z^2) / z^3 by rw [div_div, mul_comm (a z ^ 2)],
      (hex z h).2]
    simp only [Pi.mul_apply, Pi.pow_apply, id_eq]
    field_simp
    ring
  refine ⟨hv, hex, fun z hz => (hP z hz).differentiableAt.differentiableWithinAt, hV, ?_⟩
  have hy : solutionValue D B y :=
    ⟨ha.2.2.1.mono (slitDisc_mono hlt.le), ha.2.2.2.1.mono (slitDisc_mono hlt.le),
      fun z hz => ha.2.2.2.2 z (slitDisc_mono hlt.le hz)⟩
  have pair := reduction_pair D B y (fun z => z⁻¹) V hy
    (fun z hz => mul_ne_zero (Complex.exp_ne_zero _) (han z (hg.2.2.1 hz)))
    (by
      intro z hz
      have h := hg.2.2.2 z hz
      refine ((hasDerivAt_id' z).inv h).congr_deriv ?_
      change -1 / z^2 = -(1 / z) * z⁻¹
      field_simp)
    (fun z hz => inv_ne_zero (hg.2.2.2 z hz))
    (by
      intro z hz
      refine (hV z hz).congr_deriv ?_
      have h := hg.2.2.2 z hz
      have h' := han z (hg.2.2.1 hz)
      simp only [y, powerValue, one_mul, B.exp_log z hz]
      field_simp)
  refine ⟨pair.1, pair.2, ?_⟩
  intro s hs hsρ b C w hb hw
  have sub' : Metric.ball (0 : ℂ) s ⊆ Metric.ball 0 ρ := Metric.ball_subset_ball hsρ
  exact obstruction hs C (a := a) (ha.1.mono (sub'.trans sub))
    (fun z hz => han z (sub' hz)) (fun z hz => hm z (sub (sub' hz))) hb hw

end FourVolumes.EQ02.BesselLog
