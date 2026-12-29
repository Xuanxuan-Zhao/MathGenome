import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.C04_ELLIPTIC_HYPERGEOMETRIC
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.C02_GAUSS
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.EllipticData
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

open MeasureTheory Complex Set Filter Topology
noncomputable section
open scoped Real
namespace JointExpansions.AN14.Elliptic

private lemma sinBound (t : ℝ) : Real.sin t ^ 2 ≤ 1 := by
  nlinarith [Real.sin_sq_add_cos_sq t, sq_nonneg (Real.cos t)]

private lemma uBound (t : ℝ) : ‖u t‖ ≤ 1 := by
  rw [u, norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact sinBound t

private lemma cut {m : ℂ} (h : m ∈ gaussDomain) (t : ℝ) :
    1 - m * u t ∈ slitPlane := by
  rw [mul_comm]
  exact Slit.radial h ⟨_, sq_nonneg (Real.sin t), sinBound t⟩

theorem realValues : Expected.realValues := by
  intro m n hm hn
  have r (t : ℝ) : root m t = ↑(_root_.Specs.JointExpansions.AN14.Legendre.weight m t) := by
    have h : 0 ≤ 1 - m * Real.sin t ^ 2 := by
      nlinarith [sinBound t, mul_nonneg (sub_nonneg.mpr hm.le) (sq_nonneg (Real.sin t))]
    rw [_root_.Specs.JointExpansions.AN14.Legendre.weight, Real.sqrt_eq_rpow, ofReal_cpow h]
    simp [root, u]
  simp only [K, E, third, _root_.Specs.JointExpansions.AN14.Legendre.K,
    _root_.Specs.JointExpansions.AN14.Legendre.F, _root_.Specs.JointExpansions.AN14.Legendre.E,
    _root_.Specs.JointExpansions.AN14.Legendre.completeE,
    _root_.Specs.JointExpansions.AN14.Legendre.completePi,
    _root_.Specs.JointExpansions.AN14.Legendre.Pi, ← intervalIntegral.integral_ofReal,
    ofReal_div, ofReal_mul, ofReal_one, ofReal_sub, r, u, and_self]

private def coeff (a : ℂ) (k : ℕ) := rising a k / k.factorial

private lemma binom (a z : ℂ) (h : ‖z‖ < 1) :
    HasSum (fun k => coeff a k * z^k) (1 / (1-z)^a) := by
  have hz : z ∈ Metric.eball (0 : ℂ) 1 := by
    rw [Metric.mem_eball, ← ENNReal.ofReal_one, edist_lt_ofReal, dist_zero_right]
    exact h
  have H := (one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero a).hasSum hz
  rw [zero_add] at H
  refine H.congr_fun fun k => ?_
  simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, Ring.choose_eq_smul,
    Polynomial.descPochhammer_smeval_eq_ascPochhammer, Polynomial.ascPochhammer_smeval_cast,
    Polynomial.ascPochhammer_smeval_eq_eval, coeff, rising]
  ring_nf

private lemma moment (k : ℕ) :
    (∫ t in (0:ℝ)..π/2, u t ^ k) = (π/2 : ℂ) * coeff (1/2) k := by
  simp only [u, ← ofReal_pow, ← pow_mul, intervalIntegral.integral_ofReal]
  induction k with
  | zero => simp [coeff, rising]
  | succ k ih =>
    rw [Nat.mul_succ, integral_sin_pow]
    simp only [Real.sin_zero, zero_pow (Nat.succ_ne_zero _), zero_mul, Real.cos_pi_div_two,
      mul_zero, sub_zero, zero_div, zero_add, ofReal_mul, ih]
    simp only [coeff, rising, ascPochhammer_succ_right, Polynomial.eval_mul,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_natCast, Nat.factorial_succ]
    push_cast
    field_simp
    ring

private lemma integrate {ι : Type} [Countable ι] (c : ι → ℂ) (r : ι → ℕ)
    (f : ℝ → ℂ) (hc : Summable c)
    (h : ∀ t, HasSum (fun i => c i * u t ^ r i) (f t)) :
    HasSum (fun i => c i * ((π/2 : ℂ) * coeff (1/2) (r i)))
      (∫ t in (0:ℝ)..π/2, f t) := by
  have H := intervalIntegral.hasSum_integral_of_dominated_convergence
    (F := fun i t => c i * u t ^ r i) (f := f) (μ := volume) (a := 0) (b := π/2)
    (fun i _ => ‖c i‖)
    (fun i => (show Continuous (fun t => c i * u t ^ r i) by unfold u; fun_prop).aestronglyMeasurable)
    (fun i => ae_of_all _ fun t _ => by
      rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (uBound t)))
    (ae_of_all _ fun _ _ => hc.norm) intervalIntegrable_const
    (ae_of_all _ fun t _ => h t)
  exact H.congr_fun fun i => by rw [intervalIntegral.integral_const_mul, moment]

private lemma small {m : ℂ} (h : ‖m‖ < 1) (t : ℝ) : ‖m * u t‖ < 1 := by
  rw [norm_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (uBound t)) h

private lemma allowedOne : allowed 1 := by
  intro k hk
  have e := congrArg Complex.re hk
  simp at e
  linarith [(Nat.cast_nonneg (α := ℝ) k)]

private lemma gaussIntegral (a m : ℂ) (hm : ‖m‖ < 1) :
    (∫ t in (0:ℝ)..π/2, 1 / (1 - m * u t)^a) =
      (π/2 : ℂ) * gaussSeries a (1/2) 1 m := by
  have h := integrate (fun k => coeff a k * m^k) id (fun t => 1 / (1 - m * u t)^a)
    (binom a m hm).summable (fun t => (binom a _ (small hm t)).congr_fun fun k => by
      simp only [id, mul_pow, mul_assoc])
  refine h.unique (((gauss_disk a (1/2) 1 m allowedOne hm).1.mul_left (π/2 : ℂ)).congr_fun fun k => ?_)
  simp only [id, gaussCoeff, coeff, rising, ascPochhammer_eval_one]
  ring

theorem gauss : Expected.gauss := by
  intro m hm
  refine ⟨gaussIntegral _ _ hm, ?_⟩
  simpa only [neg_div, cpow_neg, one_div, inv_inv, E, root] using gaussIntegral (-1/2) m hm

private lemma productSum (n m : ℂ) (hn : ‖n‖ < 1) (hm : ‖m‖ < 1) :
    HasSum (fun i : ℕ × ℕ => n^i.1 * (coeff (1/2) i.2 * m^i.2))
      (1 / ((1-n) * (1-m)^(1/2 : ℂ))) := by
  have H := hasSum_geometric_of_norm_lt_one hn
  have B := binom (1/2) m hm
  simpa only [one_div, mul_inv] using
    H.mul B (H.summable.norm.mul_norm B.summable.norm).of_norm

theorem appell : Expected.appell := by
  constructor
  · intro n m
    funext i
    simp only [term, appellTerm, rising, ascPochhammer_eval_one]
    have hi : (i.1.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    field_simp
  intro n m hn hm
  have h := integrate (fun i : ℕ × ℕ => n^i.1 * (coeff (1/2) i.2 * m^i.2))
    (fun i => i.1+i.2) (fun t => 1 / ((1-n*u t) * root m t))
    (productSum n m hn hm).summable (fun t =>
      (productSum _ _ (small hn t) (small hm t)).congr_fun fun i => by
        rw [pow_add, mul_pow, mul_pow]; ring)
  have hs : HasSum (fun i => (π/2 : ℂ) * term n m i) (third (n,m)) := by
    refine h.congr_fun fun i => ?_
    unfold term coeff
    ring
  have hp : (π/2 : ℂ) ≠ 0 := by exact div_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) (by norm_num)
  have ht : Summable (term n m) := (summable_mul_left_iff hp).mp hs.summable
  exact ⟨ht.norm, hs.unique (ht.hasSum.mul_left _)⟩

/-- On a compact parameter ball, continuity of the partial differential gives
a constant majorant on the whole interval of integration. -/
private lemma parameterIntegral {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [ProperSpace X] {D : Set X} (ho : IsOpen D) (f : X × ℂ → ℂ)
    (hf : ∀ x ∈ D, ∀ t, AnalyticAt ℂ f (x,u t)) :
    DifferentiableOn ℂ (fun x => ∫ t in (0:ℝ)..π/2, f (x,u t)) D := by
  intro x hx
  obtain ⟨r,hr,hrD⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hx)
  let A : X →L[ℂ] X × ℂ := ContinuousLinearMap.inl ℂ X ℂ
  let d (y : X) (t : ℝ) := (fderiv ℂ f (y,u t)).comp A
  have dc (y : X) (hy : y ∈ D) (t : ℝ) :
      ContinuousAt (fun p : X × ℝ => d p.1 p.2) (y,t) := by
    have h : ContDiffAt ℂ 1 f (y,u t) := (hf y hy t).contDiffAt
    exact ((h.continuousAt_fderiv one_ne_zero).comp (f := fun p : X × ℝ => (p.1,u p.2))
      (x := (y,t)) (by unfold u; fun_prop)).clm_comp continuousAt_const
  have fc (y : X) (hy : y ∈ D) : Continuous fun t => f (y,u t) :=
    continuous_iff_continuousAt.mpr fun t =>
      (hf y hy t).continuousAt.comp (f := fun s => (y,u s)) (by unfold u; fun_prop)
  obtain ⟨C,hC⟩ := ((isCompact_closedBall x r).prod (isCompact_uIcc (a := (0:ℝ)) (b := π/2))).exists_bound_of_continuousOn
    (f := fun p => d p.1 p.2) (fun p hp => (dc _ (hrD hp.1) _).continuousWithinAt)
  have dm : Continuous (d x) := continuous_iff_continuousAt.mpr fun t =>
    (dc x hx t).comp (f := fun s => (x,s)) (by fun_prop)
  refine (intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (𝕜 := ℂ) (μ := volume) (a := 0) (b := π/2) (F := fun y t => f (y,u t))
    (F' := d) (bound := fun _ => C) (Metric.closedBall_mem_nhds x hr)
    ((ho.eventually_mem hx).mono fun y hy => (fc y hy).aestronglyMeasurable)
    ((fc x hx).intervalIntegrable _ _) dm.aestronglyMeasurable
    (ae_of_all _ fun t ht y hy => hC (y,t) ⟨hy, uIoc_subset_uIcc ht⟩)
    intervalIntegrable_const ?_).differentiableAt.differentiableWithinAt
  refine ae_of_all _ fun t _ y hy => ?_
  have hA : HasFDerivAt (fun z : X => (z,u t)) A y :=
    (hasFDerivAt_id y).prodMk (hasFDerivAt_const _ _)
  exact (hf y (hrD hy) t).differentiableAt.hasFDerivAt.comp y hA

private lemma openG : IsOpen gaussDomain :=
  isOpen_slitPlane.preimage (show Continuous (fun z : ℂ => 1-z) by fun_prop)

private lemma rootAn (m : ℂ) (hm : m ∈ gaussDomain) (t : ℝ) :
    AnalyticAt ℂ (fun p : ℂ × ℂ => (1-p.1*p.2)^(1/2 : ℂ)) (m,u t) :=
  (analyticAt_const.sub (analyticAt_fst.mul analyticAt_snd)).cpow analyticAt_const (cut hm t)

private lemma rootNe (m : ℂ) (hm : m ∈ gaussDomain) (t : ℝ) : root m t ≠ 0 :=
  cpow_ne_zero_iff.mpr (.inl (slitPlane_ne_zero (cut hm t)))

theorem holomorphic : Expected.holomorphic := by
  refine ⟨parameterIntegral openG (fun p => 1 / (1-p.1*p.2)^(1/2 : ℂ)) ?_,
    parameterIntegral openG _ rootAn,
    parameterIntegral (openG.prod openG)
      (fun p => 1 / ((1-p.1.1*p.2)*(1-p.1.2*p.2)^(1/2 : ℂ))) ?_⟩
  · intro m hm t
    exact analyticAt_const.div (rootAn m hm t) (rootNe m hm t)
  intro p hp t
  have an : AnalyticAt ℂ (fun q : (ℂ × ℂ) × ℂ => 1-q.1.1*q.2) (p,u t) :=
    analyticAt_const.sub ((analyticAt_fst.comp analyticAt_fst).mul analyticAt_snd)
  have am : AnalyticAt ℂ (fun q : (ℂ × ℂ) × ℂ => 1-q.1.2*q.2) (p,u t) :=
    analyticAt_const.sub ((analyticAt_snd.comp analyticAt_fst).mul analyticAt_snd)
  exact analyticAt_const.div (an.mul (am.cpow analyticAt_const (cut hp.2 t)))
    (mul_ne_zero (slitPlane_ne_zero (cut hp.1 t)) (rootNe _ hp.2 t))

private lemma identify (a : ℂ) (g : ℂ → ℂ) (dg : DifferentiableOn ℂ g gaussDomain)
    (h : ∀ z : ℂ, ‖z‖ < 1 → g z = (π/2 : ℂ) * gaussSeries a (1/2) 1 z)
    {m : ℂ} (hm : m ∈ gaussDomain) : g m = (π/2 : ℂ) * gaussF a (1/2) 1 m := by
  have hp : (π/2 : ℂ) ≠ 0 := div_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) (by norm_num)
  have e : (fun z => g z / (π/2 : ℂ)) =ᶠ[𝓝 0] gaussSeries a (1/2) 1 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with z hz
    rw [h z (by simpa using hz), mul_div_cancel_left₀ _ hp]
  rw [mul_comm]
  exact (div_eq_iff hp).mp ((gaussF_continuation.2 (a,1/2,1) allowedOne).2 _
    (dg.div_const _) e hm)

theorem continuation : Expected.continuation := by
  constructor
  · intro z hz
    change 1-z ∈ slitPlane
    exact mem_slitPlane_iff.mpr (.inl (by
      rw [sub_re, one_re]
      exact sub_pos.mpr ((re_le_norm z).trans_lt hz)))
  intro m hm
  exact ⟨identify _ K holomorphic.1 (fun z hz => (gauss z hz).1) hm,
    identify _ E holomorphic.2.1 (fun z hz => (gauss z hz).2) hm⟩

end JointExpansions.AN14.Elliptic
