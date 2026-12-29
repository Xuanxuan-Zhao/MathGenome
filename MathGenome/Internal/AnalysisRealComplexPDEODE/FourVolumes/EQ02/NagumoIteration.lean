import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.NagumoIteration
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.PeanoBox
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.BoxIteration
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open Set Metric Filter MeasureTheory intervalIntegral
namespace FourVolumes.EQ02
universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem affine_estimate {g : ℝ → E} {s t e c : ℝ} (ht : s ≤ t)
    (H : ∀ r ∈ Ioc s t, ‖g r‖ ≤ e + c * (r-s)) :
    ‖∫ r in s..t, g r‖ ≤ (e + c / 2 * (t-s)) * (t-s) := by
  have hi : IntervalIntegrable (fun r : ℝ => r) volume s t :=
    continuous_id.intervalIntegrable _ _
  have hj := hi.sub (intervalIntegrable_const (c := s))
  refine (intervalIntegral.norm_integral_le_of_norm_le (g := fun r => e + c * (r-s))
    ht (Eventually.of_forall H) (intervalIntegrable_const.add (hj.const_mul c))).trans ?_
  rw [intervalIntegral.integral_add intervalIntegrable_const (hj.const_mul c),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hi intervalIntegrable_const,
    integral_id, intervalIntegral.integral_const, intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul]
  exact le_of_eq (by ring)

open scoped Topology

/-- A velocity error bounded by e + c(t-s) gives a position error bounded by
(e + (c/2)(t-s))(t-s). Nagumo then halves the slope in the next velocity bound. -/
private theorem convergence {s h M : ℝ} (hh : 0 < h) (hM : 0 ≤ M)
    (u v : ℕ → ℝ → E) (x : ℝ → E)
    (hc : ContinuousOn (v 0) (Icc s (s+h))) (hz : v 0 s = 0)
    (hb : ∀ t ∈ Icc s (s+h), ‖v 0 t‖ ≤ 2*M)
    (heq : ∀ n t, t ∈ Icc s (s+h) → u (n+1) t - x t = ∫ r in s..t, v n r)
    (hn : ∀ n t, t ∈ Ioc s (s+h) → ‖v n t‖ ≤ ‖u n t - x t‖ / (t-s)) :
    TendstoUniformlyOn u x atTop (Icc s (s+h)) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let e := ε / (2*h)
  have ep : 0 < e := by unfold e; positivity
  obtain ⟨δ, hd, near⟩ := Metric.continuousWithinAt_iff.mp
    (hc s (left_mem_Icc.mpr (le_add_of_nonneg_right hh.le))) e ep
  let C := 2*M / δ
  have cp : 0 ≤ C := by unfold C; positivity
  let c := fun n : ℕ => C * (1/2 : ℝ)^n
  have cn (n) : 0 ≤ c n := by unfold c; positivity
  have step (n : ℕ) (H : ∀ r ∈ Ioc s (s+h), ‖v n r‖ ≤ e + c n * (r-s))
      (t) (ht : t ∈ Icc s (s+h)) :
      ‖u (n+1) t - x t‖ ≤ (e + c (n+1) * (t-s)) * (t-s) := by
    rw [heq n t ht, show c (n+1) = c n / 2 by unfold c; rw [pow_succ]; ring]
    exact affine_estimate ht.1 fun r hr => H r ⟨hr.1, hr.2.trans ht.2⟩
  have vel (n : ℕ) : ∀ r ∈ Ioc s (s+h), ‖v n r‖ ≤ e + c n * (r-s) := by
    induction n with
    | zero =>
      intro r hr
      have hr' : r ∈ Icc s (s+h) := ⟨hr.1.le, hr.2⟩
      simp only [c, pow_zero, mul_one]
      rcases lt_or_ge (r-s) δ with h | h
      · have hnear := near hr' (by rwa [Real.dist_eq, abs_of_pos (sub_pos.mpr hr.1)])
        rw [hz, dist_zero_right] at hnear
        exact hnear.le.trans (le_add_of_nonneg_right (mul_nonneg cp (sub_nonneg.mpr hr.1.le)))
      · have hcδ : C * δ = 2*M := div_mul_cancel₀ _ hd.ne'
        exact (hb r hr').trans (hcδ.ge.trans ((mul_le_mul_of_nonneg_left h cp).trans
          (le_add_of_nonneg_left ep.le)))
    | succ n ih =>
      intro r hr
      exact (hn _ r hr).trans ((div_le_iff₀ (sub_pos.mpr hr.1)).mpr
        (step n ih r ⟨hr.1.le, hr.2⟩))
  have lim : Tendsto c atTop (𝓝 0) := by
    simpa [c] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul C
  have small : ∀ᶠ n in atTop, c n < e/h :=
    lim.eventually (gt_mem_nhds (by positivity))
  filter_upwards [small, eventually_ge_atTop 1] with n hn' hn1 t ht
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn1)
  rw [dist_comm, dist_eq_norm]
  have hth : t-s ≤ h := by linarith [ht.2]
  have hsmall := (mul_le_mul_of_nonneg_left hth (cn (m+1))).trans_lt
    ((lt_div_iff₀ hh).mp hn')
  have eq : (e+e)*h = ε := by unfold e; field_simp; ring
  exact (step m (vel m) t ht).trans_lt
    ((mul_le_mul_of_nonneg_left hth (add_nonneg ep.le
      (mul_nonneg (cn _) (sub_nonneg.mpr ht.1)))).trans_lt
      ((mul_lt_mul_of_pos_right (add_lt_add_right hsmall e) hh).trans_eq eq))

theorem nagumoIteration :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : ℝ → E → E} {s a b M h : ℝ} {ξ : E}
    (_ha : 0 < a) (hb : 0 < b) (hh : 0 < h) (_hle : h ≤ a) (_hm : M*h ≤ b),
    ContinuousOn (Function.uncurry f) (Icc s (s+a) ×ˢ closedBall ξ b) →
    (∀ p ∈ Icc s (s+a) ×ˢ closedBall ξ b, ‖f p.1 p.2‖ ≤ M) →
    (∀ t ∈ Ioc s (s+a), ∀ y ∈ closedBall ξ b, ∀ z ∈ closedBall ξ b,
      ‖f t y - f t z‖ ≤ ‖y - z‖ / (t-s)) →
    (∃ x, ClassicalIVP (Icc s (s+a) ×ˢ closedBall ξ b) f (Icc s (s+h)) x s ξ) ∧
    ∃ H : PicardPreserves f (⟨s, left_mem_Icc.mpr (le_add_of_nonneg_right hh.le)⟩ :
        ↥(Icc s (s+h))) (⟨ξ, mem_closedBall_self hb.le⟩ : ↥(closedBall ξ b)),
      ∀ x, ClassicalIVP (Icc s (s+a) ×ˢ closedBall ξ b) f (Icc s (s+h)) x s ξ →
        TendstoUniformlyOn (fun n => ballPathFun (picardFromInitial f _ _ H n))
          x atTop (Icc s (s+h)) := by
  intro E _ _ _ f s a b M h ξ ha hb hh hle hm hf bound nag
  refine ⟨peano_right ha hb hh hle hm hf bound, ?_⟩
  let J := Icc s (s+h)
  let p : ↥J := ⟨s, left_mem_Icc.mpr (le_add_of_nonneg_right hh.le)⟩
  let q : ↥(closedBall ξ b) := ⟨ξ, mem_closedBall_self hb.le⟩
  have sub : J ⊆ Icc s (s+a) := Icc_subset_Icc le_rfl (by linarith)
  have hM : 0 ≤ M := (norm_nonneg _).trans (bound (s, ξ) ⟨sub p.property, q.property⟩)
  have box : BoxBound f (s+a/2) (a/2) ξ b M := by
    refine ⟨by linarith, hb, hM, ?_⟩
    rw [ClosedBox, add_sub_cancel_right, show s+a/2+a/2 = s+a by ring]
    exact ⟨hf, bound⟩
  have H : PicardPreserves f p q := by
    apply box.preserves ordConnected_Icc
    · rw [add_sub_cancel_right, show s+a/2+a/2 = s+a by ring]
      exact sub
    intro t ht
    change ‖ξ - ξ‖ + M * |t-s| ≤ b
    rw [sub_self, norm_zero, zero_add, abs_of_nonneg (sub_nonneg.mpr ht.1)]
    exact (mul_le_mul_of_nonneg_left (by linarith [ht.2] : t-s ≤ h) hM).trans hm
  refine ⟨H, ?_⟩
  intro x hx
  let z := picardFromInitial f p q H
  let u := fun n => ballPathFun (z n)
  let v := fun n t => f t (u n t) - f t (x t)
  have mem (n) (t) (ht : t ∈ J) : u n t ∈ closedBall ξ b := by
    change ballPathFun (z n) t ∈ _
    rw [show ballPathFun (z n) t = _ from ballPathFun_apply (z n) ⟨t, ht⟩]
    exact (z n ⟨t, ht⟩).property
  have cont (n) : ContinuousOn (fun t => f t (u n t)) J :=
    hf.comp (continuousOn_id.prodMk (ballPathFun_continuousOn (z n)))
      (fun t ht => ⟨sub ht, mem n t ht⟩)
  have cx := hx.1.2.2.2.1
  apply convergence hh hM u v x ((cont 0).sub cx)
  · have initial : u 0 s = ξ := by
      change ballPathFun (z 0) p = ξ
      rw [ballPathFun_apply]
      rfl
    simp [v, initial, hx.2.2]
  · intro t ht
    exact (norm_sub_le _ _).trans (by
      rw [two_mul]
      exact add_le_add (bound (t, u 0 t) ⟨sub ht, mem 0 t ht⟩)
        (bound (t, x t) (hx.1.2.1 t ht)))
  · intro n t ht
    have eq : u (n+1) t = ξ + ∫ r in s..t, f r (u n r) := by
      change ballPathFun (z (n+1)) t = _
      rw [show ballPathFun (z (n+1)) t = _ from ballPathFun_apply (z (n+1)) ⟨t, ht⟩]
      unfold z picardFromInitial picardIterate
      rw [Function.iterate_succ_apply']
      rfl
    have ex := (hx.1.rebase hx.2.1).2.2.2.2.2 t ht
    rw [hx.2.2] at ex
    have seg := hx.1.1.1.uIcc_subset hx.2.1 ht
    unfold v
    rw [eq, ex, add_sub_add_left_eq_sub, intervalIntegral.integral_sub
      ((cont n).mono seg).intervalIntegrable (cx.mono seg).intervalIntegrable]
  · intro n t ht
    have ht' : t ∈ J := ⟨ht.1.le, ht.2⟩
    exact nag t ⟨ht.1, (sub ht').2⟩ _ (mem n t ht') _ (hx.1.2.1 t ht').2

end FourVolumes.EQ02
