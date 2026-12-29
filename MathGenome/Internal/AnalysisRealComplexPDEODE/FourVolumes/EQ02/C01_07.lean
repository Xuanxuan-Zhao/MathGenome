import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.C01_07
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.PicardMap
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.Overlap
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Normed

open Set Filter MeasureTheory Function
open scoped Topology Nat
namespace FourVolumes.EQ02

private theorem factorial_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : ℝ → E → E} {s₀ a : ℝ} {c : E} {b M L : ℝ}
    {J : Set ℝ} [CompactSpace ↥J] {s : J} {ξ : ↥(Metric.closedBall c b)}
    (hf : BoxBound f s₀ a c b M) (hl : BoxLipschitz f s₀ a c b L)
    (hj : OrdConnected J) (sub : J ⊆ Icc (s₀ - a) (s₀ + a))
    (H : PicardPreserves f s ξ) (z w : BallPath J c b) (n : ℕ) (t : J) :
    dist (((picardMap f s ξ H)^[n] z) t) (((picardMap f s ξ H)^[n] w) t) ≤
      (L * |t.val - s.val|)^n / n ! * dist z w := by
  let K := picardMap f s ξ H
  let g := fun (u : BallPath J c b) r => f r (ballPathFun u r)
  have hint (u : BallPath J c b) (v : J) : IntervalIntegrable (g u) volume s.val v.val := by
    have hg : ContinuousOn (g u) J := by
      apply hf.2.2.2.1.comp (continuousOn_id.prodMk (ballPathFun_continuousOn u))
      intro r hr
      refine ⟨sub hr, ?_⟩
      change ballPathFun u r ∈ Metric.closedBall c b
      rw [ballPathFun_apply u ⟨r, hr⟩]
      exact (u ⟨r, hr⟩).property
    exact (hg.mono (hj.uIcc_subset s.property v.property)).intervalIntegrable
  induction n generalizing t with
  | zero => simpa using ContinuousMap.dist_apply_le_dist (f := z) (g := w) t
  | succ n ih =>
    rw [iterate_succ_apply', iterate_succ_apply']
    change dist ((ξ : E) + ∫ r in s.val..t.val, g (K^[n] z) r)
      ((ξ : E) + ∫ r in s.val..t.val, g (K^[n] w) r) ≤ _
    rw [dist_add_left, dist_eq_norm, ← intervalIntegral.integral_sub (hint _ t) (hint _ t),
      intervalIntegral.norm_intervalIntegral_eq]
    have hL := hl.1
    refine le_trans (b := ∫ r in uIoc s.val t.val,
      L^(n+1) * |r - s.val|^n / n ! * dist z w) ?_ ?_
    · apply MeasureTheory.norm_integral_le_of_norm_le (Continuous.integrableOn_uIoc (by fun_prop))
      apply (ae_restrict_mem measurableSet_Ioc).mono
      intro r hr
      have hrJ := hj.uIcc_subset s.property t.property (uIoc_subset_uIcc hr)
      let v : J := ⟨r, hrJ⟩
      dsimp only [g]
      rw [ballPathFun_apply _ v, ballPathFun_apply _ v]
      refine (hl.2 r (sub hrJ) _ ((K^[n] z) v).property _ ((K^[n] w) v).property).trans ?_
      rw [← dist_eq_norm, pow_succ', mul_assoc, mul_div_assoc, mul_assoc, ← mul_pow]
      exact mul_le_mul_of_nonneg_left (ih v) hL
    · apply le_of_abs_le
      rw [← intervalIntegral.abs_intervalIntegral_eq, intervalIntegral.integral_mul_const,
        intervalIntegral.integral_div, intervalIntegral.integral_const_mul, abs_mul, abs_div,
        abs_mul, intervalIntegral.abs_intervalIntegral_eq, integral_pow_abs_sub_uIoc, abs_div,
        abs_pow, abs_pow, abs_dist, abs_of_nonneg hL, abs_abs, mul_div, div_div, ← abs_mul,
        ← Nat.cast_succ, ← Nat.cast_mul, ← Nat.factorial_succ, Nat.abs_cast, ← mul_pow]

private theorem factorial_limit {X : Type*} [MetricSpace X] [CompleteSpace X]
    (K : X → X) (x : X) (q : ℝ) (hc : Continuous K)
    (bound : ∀ z w : X, ∀ n : ℕ, dist (K^[n] z) (K^[n] w) ≤ q^n / n ! * dist z w) :
    ∃ p, K p = p ∧ (∀ w, K w = w → w = p) ∧
      ∀ z, Tendsto (fun n => K^[n] z) atTop (𝓝 p) ∧
        ∀ j : ℕ, dist (K^[j] z) p ≤ dist (K z) z * ∑' m : ℕ, q^(j+m) / (j+m)! := by
  have hs := Real.summable_pow_div_factorial q
  have step (z : X) (n : ℕ) :
      dist (K^[n] z) (K^[n.succ] z) ≤ dist (K z) z * (q^n / n !) := by
    rw [iterate_succ_apply, dist_comm, mul_comm]
    exact bound _ _ _
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_dist_le_of_summable _ (step x) (hs.mul_left _))
  have fix : K p = p := by
    apply tendsto_nhds_unique (hc.continuousAt.tendsto.comp hp)
    simpa only [comp_def, iterate_succ_apply'] using (tendsto_add_atTop_iff_nat 1).mpr hp
  have conv (z : X) : Tendsto (fun n => K^[n] z) atTop (𝓝 p) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
      (hs.mul_right (dist z p)).tendsto_atTop_zero
    have e : K^[n] p = p := IsFixedPt.iterate fix n
    simpa only [e] using bound z p n
  refine ⟨p, fix, ?_, fun z => ⟨conv z, fun j => ?_⟩⟩
  · intro w hw
    have e : ∀ n : ℕ, K^[n] w = w := IsFixedPt.iterate hw
    exact tendsto_nhds_unique tendsto_const_nhds (by simpa only [e] using conv w)
  · rw [← tsum_mul_left]
    exact dist_le_tsum_of_dist_le_of_tendsto _ (step z) (hs.mul_left _) (conv z) j

theorem picardFactorial :
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : ℝ → E → E} {s a : ℝ} {c : E} {b M L h : ℝ}
    (hf : BoxBound f s a c b M) (_ : BoxLipschitz f s a c b L)
    (hh : 0 < h) (_ : h ≤ a) (_ : M * h ≤ b),
    let J := Icc (s - h) (s + h)
    let S : J := ⟨s, sub_le_self _ hh.le, le_add_of_nonneg_right hh.le⟩
    let ξ : ↥(Metric.closedBall c b) := ⟨c, Metric.mem_closedBall_self hf.2.1.le⟩
    ∃ H : PicardPreserves f S ξ,
      (∀ z w : BallPath J c b, ∀ n : ℕ, ∀ t : J,
        dist (picardIterate f S ξ H z n t) (picardIterate f S ξ H w n t) ≤
          (L * |t.val - s|)^n / n ! * ballPathDist z w) ∧
      ∃ p : BallPath J c b, picardMap f S ξ H p = p ∧
        ClassicalIVP (ClosedBox s a c b) f J (ballPathFun p) s c ∧
        (∀ y, ClassicalIVP (ClosedBox s a c b) f J y s c → EqOn y (ballPathFun p) J) ∧
        ∀ z : BallPath J c b, Tendsto (picardIterate f S ξ H z) atTop (𝓝 p) ∧
          ∀ j : ℕ, ballPathDist (picardIterate f S ξ H z j) p ≤
            ballPathDist (picardMap f S ξ H z) z * ∑' m : ℕ, (L*h)^(j+m) / (j+m)! := by
  intro E _ _ _ f s a c b M L h hf hl hh ha room J S ξ
  have hj : SolutionInterval J :=
    ⟨ordConnected_Icc, s - h, left_mem_Icc.mpr (by linarith), s + h,
      right_mem_Icc.mpr (by linarith), by linarith⟩
  have sub : J ⊆ Icc (s - a) (s + a) :=
    Icc_subset_Icc (sub_le_sub_left ha _) (add_le_add_right ha _)
  have time : ∀ t ∈ J, |t - S.val| ≤ h := by
    intro t ht
    change |t - s| ≤ h
    exact abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨H, lip, crit, _⟩ := picardMap_estimates (ξ := ξ) hf hl hj sub time
    (by simpa [ξ] using room)
  let K := picardMap f S ξ H
  have point := factorial_bound hf hl hj.1 sub H
  have hL := hl.1
  have hc : Continuous K := by
    have hK : LipschitzWith ⟨L*h, by positivity⟩ K :=
      lipschitzWith_iff_dist_le_mul.mpr lip
    exact hK.continuous
  have bound (z w : BallPath J c b) (n : ℕ) :
      dist (K^[n] z) (K^[n] w) ≤ (L*h)^n / n ! * dist z w := by
    apply (ContinuousMap.dist_le (by positivity)).mpr
    intro t
    refine (point z w n t).trans ?_
    have ht := time t t.property
    gcongr
  let := FiniteDimensional.complete ℝ E
  obtain ⟨p, fix, unique, conv⟩ := factorial_limit K (constantBallPath J ξ) (L*h) hc bound
  refine ⟨H, point, p, fix, (crit p).mp fix, ?_, conv⟩
  intro y hy
  let w : BallPath J c b :=
    ⟨fun t => ⟨y t, (hy.1.2.1 t t.property).2⟩,
      (continuousOn_iff_continuous_domRestrict.mp hy.1.2.2.1).subtype_mk _⟩
  have e : EqOn y (ballPathFun w) J := fun t ht => (ballPathFun_apply w ⟨t, ht⟩).symm
  have hw : K w = w := by
    apply ContinuousMap.ext
    intro t
    apply Subtype.ext
    change c + (∫ r in s..t.val, f r (ballPathFun w r)) = y t.val
    have eq := (ivp_iff_integral hj S.property hy.1.2.1 hy.1.2.2.1 hf.2.2.2.1).mp hy t t.property
    refine Eq.trans ?_ eq.symm
    congr 1
    apply intervalIntegral.integral_congr
    intro r hr
    exact congrArg (f r) (e (hj.1.uIcc_subset S.property t.property hr)).symm
  rwa [← unique w hw]

theorem picardWindow {a b M : ℝ} (ha : 0 < a) (hb : 0 < b) (hm : 0 ≤ M) :
    let h := if M = 0 then a else min a (b / M)
    0 < h ∧ h ≤ a ∧ M * h ≤ b := by
  by_cases e : M = 0
  · simp [e, ha, hb.le]
  have hp := lt_of_le_of_ne hm (Ne.symm e)
  simp only [ite_eq_right e]
  exact ⟨lt_min ha (div_pos hb hp), min_le_left _ _,
    by rw [mul_comm]; exact (le_div_iff₀ hp).mp (min_le_right _ _)⟩

theorem picardOverlap.{u} : OverlapTypes.LocalStateLipschitzOnTime.eqOn_overlap.{u} := by
  intro E _ _ _ U f I J x y s ho hc hl hx hy hs e
  exact hl.eqOn_overlap ho hc hx hy hs e

end FourVolumes.EQ02
