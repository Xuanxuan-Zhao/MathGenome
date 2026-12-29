import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.LaguerreGenerating
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

open Polynomial
noncomputable section
namespace JointExpansions.AN14

private def raiseL (b : ℝ) (p : ℝ[X]) :=
  C b * p + X * derivative p - X * p

private lemma commuteL (b c : ℝ) (p : ℝ[X]) :
    raiseL b (raiseL c p) = raiseL c (raiseL b p) := by
  simp only [raiseL, map_sub, map_add, derivative_mul, derivative_X,
    derivative_C]
  ring

-- Commuting the raising operators keeps the parameter fixed in this step.
private lemma fixedStep (n : ℕ) (a : ℝ) :
    laguerreRaw (n+1) a = raiseL (a+n+1) (laguerreRaw n a) := by
  induction n generalizing a with
  | zero => simp [laguerreRaw, raiseL]
  | succ n ih =>
    change raiseL (a+1) (laguerreRaw (n+1) (a+1)) =
      raiseL _ (raiseL (a+1) (laguerreRaw n (a+1)))
    rw [ih, commuteL, Nat.cast_succ, show a+1+n+1 = a+(n+1 : ℝ)+1 by ring]

private lemma rawD (n : ℕ) (a : ℝ) :
    derivative (laguerreRaw (n+1) a) = -C ((n : ℝ)+1) * laguerreRaw n (a+1) := by
  induction n generalizing a with
  | zero => simp [laguerreRaw]
  | succ n ih =>
    change derivative (raiseL (a+1) (laguerreRaw (n+1) (a+1))) =
      -C _ * raiseL (a+1+1) (laguerreRaw n (a+1+1))
    simp only [raiseL, map_sub, map_add, derivative_mul, derivative_X,
      derivative_C, derivative_one, ih, map_neg, Nat.cast_succ, map_one]
    rw [laguerreRaw]
    simp only [map_add, map_one]
    ring

private lemma shiftL (n : ℕ) (a : ℝ) :
    laguerreRaw n (a+1) = laguerreRaw n a - derivative (laguerreRaw n a) := by
  cases n with
  | zero => simp [laguerreRaw]
  | succ n =>
    rw [rawD, fixedStep n (a+1), laguerreRaw]
    simp only [raiseL, map_add, map_one]
    ring

theorem laguerre_derivative (a : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    derivative (laguerre a n) = -laguerre (a+1) (n-1) := by
  obtain _ | n := n
  · omega
  simp only [laguerre, Nat.succ_sub_one, derivative_C_mul, rawD, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_succ]
  rw [← mul_assoc, mul_neg, ← map_mul, neg_mul]
  rw [show (((n : ℝ)+1)*n.factorial)⁻¹ * (n+1 : ℝ) = (n.factorial : ℝ)⁻¹ by field_simp]

private lemma rawRec (n : ℕ) (a : ℝ) :
    laguerreRaw (n+2) a =
    (C (2*((n : ℝ)+1)+a+1) - X) * laguerreRaw (n+1) a -
      C ((n : ℝ)+1+a) * C ((n : ℝ)+1) * laguerreRaw n a := by
  rw [fixedStep (n+1), raiseL, rawD, shiftL, fixedStep n, raiseL]
  simp only [Nat.cast_succ, map_add, map_one, map_mul, map_ofNat]
  ring

private lemma scaleL (n : ℕ) :
    C ((n : ℝ)+1) * C ((n+1).factorial : ℝ)⁻¹ = C (n.factorial : ℝ)⁻¹ := by
  rw [← map_mul, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  congr 1
  field_simp

theorem laguerre_recurrence (a : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    C ((n : ℝ)+1) * laguerre a (n+1) =
      (C (2*(n : ℝ)+a+1) - X) * laguerre a n - C ((n : ℝ)+a) * laguerre a (n-1) := by
  obtain _ | n := n
  · omega
  unfold laguerre
  rw [← mul_assoc, scaleL, Nat.succ_sub_one, rawRec, Nat.cast_succ, ← scaleL n]
  ring

private lemma slitL {t : ℂ} (ht : t ∈ Metric.ball (0 : ℂ) 1) :
    1-t ∈ Complex.slitPlane := by
  rw [Metric.mem_ball, dist_zero_right] at ht
  exact Complex.mem_slitPlane_iff.mpr (.inl (by simpa using sub_pos.mpr ((Complex.re_le_norm t).trans_lt ht)))

-- The proposed nth derivative, with the factorial absorbed in laguerreRaw.
private def termL (a x : ℝ) (n : ℕ) (t : ℂ) :=
  (1-t) ^ (-(a : ℂ)-1-n) * Complex.exp (-↑x*t/(1-t)) *
    aeval ((x : ℂ)/(1-t)) (laguerreRaw n a)

private lemma termStep (a x : ℝ) (n : ℕ) {t : ℂ} (ht : t ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt (termL a x n) (termL a x (n+1) t) t := by
  have hs := slitL ht
  have hn := Complex.slitPlane_ne_zero hs
  have hd := (hasDerivAt_id' t).const_sub (1 : ℂ)
  have hp := hd.cpow_const (c := -(a : ℂ)-1-n) hs
  have he := (((hasDerivAt_id' t).const_mul (-(x : ℂ))).div hd hn).cexp
  have hy := (hasDerivAt_const t (x : ℂ)).div hd hn
  have hq := ((laguerreRaw n a).hasDerivAt_aeval ((x : ℂ)/(1-t))).comp t hy
  convert (hp.mul he).mul hq using 1 <;> try rfl
  unfold termL
  rw [fixedStep, raiseL]
  simp only [map_sub, map_add, map_mul, aeval_C, aeval_X, Nat.cast_succ,
    Pi.div_apply, Pi.mul_apply, Function.comp_apply, map_natCast, map_one]
  rw [← sub_sub, Complex.cpow_sub (-(a : ℂ)-1-n) 1 hn, Complex.cpow_one]
  change (1-t) ^ (-(a : ℂ)-1-n) / (1-t) * _ *
    (((a : ℂ) + n + 1) * _ + _ - _) = _
  field_simp
  ring

private lemma termIter (a x : ℝ) (n : ℕ) {t : ℂ} (ht : t ∈ Metric.ball (0 : ℂ) 1) :
    iteratedDeriv n (termL a x 0) t = termL a x n t := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ]
    apply Eq.trans _ (termStep a x n ht).deriv
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [Metric.isOpen_ball.mem_nhds ht] with y hy using ih hy

private lemma termDiff (a x : ℝ) :
    DifferentiableOn ℂ (termL a x 0) (Metric.ball 0 1) :=
  fun _ ht => (termStep a x 0 ht).differentiableAt.differentiableWithinAt

theorem laguerre_branch (a : ℝ) (_ha : -1 < a) (x : ℝ) :
    let G := fun t : ℂ => (1-t) ^ (-(a : ℂ)-1) * Complex.exp (-↑x*t/(1-t))
    AnalyticOnNhd ℂ G (Metric.ball 0 1) ∧ G 0 = 1 := by
  constructor
  · have h0 : termL a x 0 = fun t : ℂ =>
        (1-t) ^ (-(a : ℂ)-1) * Complex.exp (-↑x*t/(1-t)) := by
      funext t
      simp [termL, laguerreRaw]
    simpa only [h0] using (termDiff a x).analyticOnNhd Metric.isOpen_ball
  · simp

theorem laguerre_generating (a : ℝ) (_ha : -1 < a) (x : ℝ) (t : ℂ) (ht : ‖t‖ < 1) :
    HasSum (fun n : ℕ => Complex.ofReal ((laguerre a n).eval x) * t ^ n)
      ((1-t) ^ (-(a : ℂ)-1) * Complex.exp (-↑x*t/(1-t))) := by
  have h := Complex.hasSum_taylorSeries_on_ball (termDiff a x)
    (z := t) (by simpa using ht)
  have hz : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by simp
  simp_rw [termIter a x _ hz] at h
  have hev (p : ℝ[X]) : aeval (x : ℂ) p = Complex.ofReal (p.eval x) :=
    eval₂_at_apply (algebraMap ℝ ℂ) x
  simpa [termL, laguerreRaw, laguerre, hev, mul_comm, mul_left_comm, mul_assoc] using h

end JointExpansions.AN14
