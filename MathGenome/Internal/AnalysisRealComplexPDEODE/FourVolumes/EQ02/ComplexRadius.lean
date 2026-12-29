import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.ComplexRadius
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp

noncomputable section
open Metric Set Filter Topology
namespace FourVolumes.EQ02.ComplexRadius
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {s : ℂ} {x : E} {a b M R : ℝ} {f : ℂ × E → E}

omit [FiniteDimensional ℂ E] in
private lemma radial {g d : ℂ → E} {C : ℝ} {n : ℕ}
    (hg : g s = 0) (hd : ∀ z ∈ ball s R, HasDerivAt g (d z) z)
    (hb : ∀ z ∈ ball s R, ‖d z‖ ≤ C * dist z s ^ n / n.factorial)
    (z : ℂ) (hz : z ∈ ball s R) :
    ‖g z‖ ≤ C * dist z s ^ (n+1) / (n+1).factorial := by
  let p := fun t : ℝ => s + (t : ℂ) * (z - s)
  have dp (t : ℝ) : HasDerivAt p (z-s) t := by
    simpa [p] using (((hasDerivAt_id' (t : ℂ)).mul_const (z-s)).const_add s).comp_ofReal
  have hp (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : dist (p t) s = t * dist z s := by
    simp [p, dist_eq_norm, abs_of_nonneg ht.1]
  have pm (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : p t ∈ ball s R := by
    rw [mem_ball, hp t ht]
    exact lt_of_le_of_lt (mul_le_of_le_one_left dist_nonneg ht.2) hz
  have dg (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt (g ∘ p) ((z-s) • d (p t)) t := (hd _ (pm t ht)).scomp t (dp t)
  let A := C * dist z s ^ (n+1) / (n+1).factorial
  have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (f := g ∘ p) (a := 0) (b := 1)
    (fun t ht => (dg t ht).continuousAt.continuousWithinAt)
    (fun t ht => (dg t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (B := fun t => A * t ^ (n+1)) (by simp [p, hg])
    (fun t => ((hasDerivAt_id' t).pow (n+1)).const_mul A)
  have h1 := h (by
    intro t ht
    rw [norm_smul]
    refine (mul_le_mul_of_nonneg_left (hb _ (pm t (Ico_subset_Icc_self ht))) (norm_nonneg _)).trans ?_
    rw [hp t (Ico_subset_Icc_self ht), ← dist_eq_norm]
    simp only [A, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      Nat.add_sub_cancel, mul_one, mul_pow, pow_succ]
    apply le_of_eq
    field_simp
    ) (right_mem_Icc.mpr zero_le_one)
  simpa [p,A] using h1

private lemma iterates
    (hf : AnalyticOnNhd ℂ f (ball s a ×ˢ ball x b))
    (hm : ∀ q ∈ ball s a ×ˢ ball x b, ‖f q‖ ≤ M)
    (hM : 0 ≤ M) (ha : R ≤ a) (hb : ∀ r < R, M * r < b) :
    ∃ W : ℕ → ℂ → E, W 0 = (fun _ => x) ∧
      (∀ j, W j s = x) ∧
      (∀ j z, z ∈ ball s R → dist (W j z) x ≤ M * dist z s) ∧
      (∀ j, DifferentiableOn ℂ (W j) (ball s R)) ∧
      ∀ j z, z ∈ ball s R → HasDerivAt (W (j+1)) (f (z, W j z)) z := by
  let := FiniteDimensional.complete ℂ E
  let S := {w : ℂ → E // w s = x ∧
    (∀ z ∈ ball s R, dist (w z) x ≤ M * dist z s) ∧ DifferentiableOn ℂ w (ball s R)}
  let w₀ : S := ⟨fun _ => x, rfl, fun z _ => by simp [mul_nonneg hM dist_nonneg],
    differentiableOn_const _⟩
  have step (w : S) : ∃ v : S, ∀ z ∈ ball s R, HasDerivAt v.val (f (z, w.val z)) z := by
    have mem (z : ℂ) (hz : z ∈ ball s R) : (z, w.val z) ∈ ball s a ×ˢ ball x b :=
      ⟨ball_subset_ball ha hz, (w.property.2.1 z hz).trans_lt (hb _ hz)⟩
    have D : DifferentiableOn ℂ (fun z => f (z, w.val z)) (ball s R) := by
      intro z hz
      exact ((hf _ (mem z hz)).differentiableAt.comp z
        (differentiableAt_id.prodMk (w.property.2.2.differentiableAt
          (isOpen_ball.mem_nhds hz)))).differentiableWithinAt
    obtain ⟨v,hv,dv⟩ := D.isExactOn_ball.with_val_at s x
    refine ⟨⟨v,hv,?_,fun z hz => (dv z hz).differentiableAt.differentiableWithinAt⟩,dv⟩
    intro z hz
    have hs : s ∈ ball s R := mem_ball_self (dist_nonneg.trans_lt (mem_ball.mp hz))
    rw [dist_eq_norm, dist_eq_norm, ← hv]
    exact (convex_ball s R).norm_image_sub_le_of_norm_deriv_le
      (fun y hy => (dv y hy).differentiableAt)
      (fun y hy => by rw [(dv y hy).deriv]; exact hm _ (mem y hy)) hs hz
  choose T hT using step
  let W (j : ℕ) := T^[j] w₀
  refine ⟨fun j => (W j).val,rfl,fun j => (W j).property.1,
    fun j => (W j).property.2.1,fun j => (W j).property.2.2, fun j => ?_⟩
  simp only [W, Function.iterate_succ_apply']
  exact hT _

private lemma lipschitz (hf : AnalyticOnNhd ℂ f (ball s a ×ˢ ball x b))
    {r c : ℝ} (hr : r < a) (hc : c < b) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ z ∈ ball s r, ∀ y ∈ closedBall x c, ∀ w ∈ closedBall x c,
      dist (f (z,y)) (f (z,w)) ≤ L * dist y w := by
  let := FiniteDimensional.proper ℂ E
  have h : LocallyLipschitzOn (closedBall s r ×ˢ closedBall x c) f := by
    intro q hq
    obtain ⟨K,t,ht,hd⟩ := (hf q ⟨closedBall_subset_ball hr hq.1,
      closedBall_subset_ball hc hq.2⟩).hasStrictFDerivAt.exists_lipschitzOnWith
    exact ⟨K,t,mem_nhdsWithin_of_mem_nhds ht,hd⟩
  obtain ⟨K,hK⟩ := h.exists_lipschitzOnWith_of_compact
    ((isCompact_closedBall ..).prod (isCompact_closedBall ..))
  refine ⟨K,K.coe_nonneg,fun z hz y hy w hw => ?_⟩
  have hz' := ball_subset_closedBall hz
  simpa [Prod.dist_eq, max_eq_right dist_nonneg] using
    hK.dist_le_mul (x := (z,y)) (y := (z,w)) ⟨hz',hy⟩ ⟨hz',hw⟩

omit [FiniteDimensional ℂ E] in
private lemma factorial_bound {D d : ℕ → ℂ → E} {L C : ℝ} {k : ℕ}
    (hL : 0 ≤ L)
    (h0 : ∀ z ∈ ball s R, ‖D 0 z‖ ≤ C * dist z s ^ k / k.factorial)
    (hs : ∀ i, D (i+1) s = 0)
    (hd : ∀ i z, z ∈ ball s R → HasDerivAt (D (i+1)) (d i z) z)
    (hb : ∀ i z, z ∈ ball s R → ‖d i z‖ ≤ L * ‖D i z‖) :
    ∀ i : ℕ, ∀ z ∈ ball s R, ‖D i z‖ ≤ C * L^i * dist z s ^ (k+i) / (k+i).factorial := by
  intro i
  induction i with
  | zero => simpa using h0
  | succ i ih =>
    apply radial (n := k+i) (hs i) (hd i)
    intro z hz
    refine ((hb i z hz).trans (mul_le_mul_of_nonneg_left (ih z hz) hL)).trans ?_
    exact le_of_eq (by rw [pow_succ]; ring)

private lemma convergence {W : ℕ → ℂ → E}
    (hf : AnalyticOnNhd ℂ f (ball s a ×ˢ ball x b))
    (hM : 0 ≤ M) (ha : R ≤ a) (hb : ∀ r < R, M * r < b)
    (h0 : W 0 = (fun _ => x)) (hs : ∀ j, W j s = x)
    (hw : ∀ j z, z ∈ ball s R → dist (W j z) x ≤ M * dist z s)
    (hd : ∀ j z, z ∈ ball s R → HasDerivAt (W (j+1)) (f (z, W j z)) z) :
    ∃ w : ℂ → E, ∀ r : ℝ, 0 < r → r < R → TendstoUniformlyOn W w atTop (ball s r) := by
  let := FiniteDimensional.complete ℂ E
  let D := fun (i : ℕ) z => W (i+1) z - W i z
  refine ⟨fun z => (∑' i, D i z) + x, fun r hr hrR => ?_⟩
  obtain ⟨L,hL,lip⟩ := lipschitz hf (hrR.trans_le ha) (hb r hrR)
  have sub := ball_subset_ball (x := s) hrR.le
  have mem (j : ℕ) (z : ℂ) (hz : z ∈ ball s r) : W j z ∈ closedBall x (M*r) :=
    (hw j z (sub hz)).trans (mul_le_mul_of_nonneg_left (mem_ball.mp hz).le hM)
  have est := factorial_bound (D := D) (C := M) (k := 1) (R := r) (s := s)
    (d := fun i z => f (z,W (i+1) z) - f (z,W i z)) hL
    (fun z hz => by simpa [D,h0,dist_eq_norm] using hw 1 z (sub hz))
    (fun i => by simp [D,hs])
    (fun i z hz => (hd (i+1) z (sub hz)).sub (hd i z (sub hz)))
    (fun i z hz => by simpa [D,dist_eq_norm] using lip z hz _ (mem (i+1) z hz) _ (mem i z hz))
  have hU := tendstoUniformlyOn_tsum_nat (f := D) (s := ball s r)
    ((Real.summable_pow_div_factorial (L*r)).mul_left (M*r)) (by
      intro i z hz
      refine (est i z hz).trans ?_
      rw [Nat.add_comm 1 i]
      calc
        _ ≤ M * L^i * r^(i+1) / (i+1).factorial := by
          gcongr
          exact (mem_ball.mp hz).le
        _ ≤ M * L^i * r^(i+1) / i.factorial := by
          gcongr
          exact Nat.le_succ _
        _ = _ := by rw [mul_pow, pow_succ]; ring)
  rw [Metric.tendstoUniformlyOn_iff] at hU ⊢
  intro ε hε
  filter_upwards [hU ε hε] with n hn z hz
  have H := hn z hz
  dsimp only [D] at H
  rw [Finset.sum_range_sub (fun j => W j z),h0] at H
  simpa [dist_eq_norm, sub_sub_eq_add_sub, add_comm, add_left_comm, add_assoc, D] using H

private lemma unique {v w : ℂ → E}
    (hf : AnalyticOnNhd ℂ f (ball s a ×ˢ ball x b)) (ha : 0 < a) (hb : 0 < b)
    (hv : v s = x) (hw : w s = x)
    (dv : ∀ z ∈ ball s R, HasDerivAt v (f (z,v z)) z)
    (dw : ∀ z ∈ ball s R, HasDerivAt w (f (z,w z)) z) :
    EqOn v w (ball s R) := by
  let := FiniteDimensional.complete ℂ E
  by_cases hR : 0 < R
  swap
  · simp [ball_eq_empty.mpr (le_of_not_gt hR)]
  have hs : s ∈ ball s R := mem_ball_self hR
  have av : DifferentiableOn ℂ v (ball s R) :=
    fun z hz => (dv z hz).differentiableAt.differentiableWithinAt
  have aw : DifferentiableOn ℂ w (ball s R) :=
    fun z hz => (dw z hz).differentiableAt.differentiableWithinAt
  apply (av.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
    (aw.analyticOnNhd isOpen_ball) (convex_ball s R).isPreconnected hs
  have nv := (dv s hs).continuousAt
  have nw := (dw s hs).continuousAt
  have H : ∀ᶠ z in 𝓝 s, z ∈ ball s R ∧ v z ∈ closedBall x (b/2) ∧ w z ∈ closedBall x (b/2) :=
    by
      have Hv : v ⁻¹' closedBall x (b/2) ∈ 𝓝 s := nv.preimage_mem_nhds (by rw [hv]; exact closedBall_mem_nhds _ (half_pos hb))
      have Hw : w ⁻¹' closedBall x (b/2) ∈ 𝓝 s := nw.preimage_mem_nhds (by rw [hw]; exact closedBall_mem_nhds _ (half_pos hb))
      filter_upwards [ball_mem_nhds s hR, Hv, Hw] with z hz h1 h2 using ⟨hz,h1,h2⟩
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp H
  obtain ⟨L,hL,lip⟩ := lipschitz hf (half_lt_self ha) (half_lt_self hb)
  let t := min r (a/2)
  have mem {z : ℂ} (hz : z ∈ ball s t) := sub (ball_subset_ball (min_le_left ..) hz)
  have est := factorial_bound (D := fun _ z => v z - w z) (C := b) (k := 0)
    (R := t) (s := s) (d := fun _ z => f (z,v z) - f (z,w z)) hL
    (by
      intro z hz
      simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one, ← dist_eq_norm]
      obtain ⟨_,h1,h2⟩ := mem hz
      exact (dist_triangle_right _ _ x).trans
        ((add_le_add (mem_closedBall.mp h1) (mem_closedBall.mp h2)).trans (by linarith)))
    (fun i => by simp [hv,hw])
    (fun i z hz => (dv z (mem hz).1).sub (dw z (mem hz).1))
    (fun i z hz => by
      simpa [dist_eq_norm] using lip z (ball_subset_ball (min_le_right ..) hz)
        _ (mem hz).2.1 _ (mem hz).2.2)
  filter_upwards [ball_mem_nhds s (show 0 < t from lt_min hr (half_pos ha))] with z hz
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  apply ge_of_tendsto ((Real.summable_pow_div_factorial (L * dist z s)).mul_left b).tendsto_atTop_zero
  exact Eventually.of_forall fun i => by
    simpa [mul_pow, mul_div_assoc, mul_assoc] using est i z hz

theorem complexRadius : Expected.complexRadius := by
  intro E _ _ _ s x a b M f ha hb hf hm R
  let := FiniteDimensional.complete ℂ E
  have hM : 0 ≤ M := (norm_nonneg _).trans
    (hm (s,x) ⟨mem_ball_self ha, mem_ball_self hb⟩)
  have hR : 0 < R ∧ R ≤ a ∧ ∀ r < R, M*r < b := by
    unfold R
    split
    · rename_i he
      exact ⟨ha,le_rfl,fun r _ => by simpa [he] using hb⟩
    · rename_i hn
      have hp := lt_of_le_of_ne hM (Ne.symm hn)
      exact ⟨lt_min ha (div_pos hb hp),min_le_left ..,fun r hr => by
        rw [mul_comm]
        exact (lt_div_iff₀ hp).mp (lt_min_iff.mp hr).2⟩
  obtain ⟨W,h0,hs,hw,dW,hd⟩ := iterates hf hm hM hR.2.1 hR.2.2
  obtain ⟨w,lim⟩ := convergence hf hM hR.2.1 hR.2.2 h0 hs hw hd
  have init : w s = x := by
    have h := (lim (R/2) (half_pos hR.1) (half_lt_self hR.1)).tendsto_at
      (mem_ball_self (half_pos hR.1))
    exact tendsto_nhds_unique h (by simp [hs])
  have sol : ∀ z ∈ ball s R, dist (w z) x ≤ M * dist z s ∧ w z ∈ ball x b ∧
      HasDerivAt w (f (z,w z)) z := by
    intro z hz
    obtain ⟨r,hzr,hr⟩ := exists_between (mem_ball.mp hz)
    have hz' : z ∈ ball s r := hzr
    have hu := (lim r (dist_nonneg.trans_lt hzr) hr).tendstoLocallyUniformlyOn
    have ht := hu.tendsto_at hz'
    have hwz := le_of_tendsto (ht.dist (tendsto_const_nhds (x := x)))
      (Eventually.of_forall fun i => hw i z hz)
    have hwb : w z ∈ ball x b := hwz.trans_lt (hR.2.2 _ hz)
    refine ⟨hwz,hwb,?_⟩
    have hD : ∀ᶠ j in atTop, DifferentiableOn ℂ (W j) (ball s r) :=
      Eventually.of_forall fun j => (dW j).mono (ball_subset_ball hr.le)
    have hder := ((hu.deriv hD isOpen_ball).tendsto_at hz').comp (tendsto_add_atTop_nat 1)
    have hcont := (hf (z,w z) ⟨ball_subset_ball hR.2.1 hz,hwb⟩).continuousAt
    have he : deriv w z = f (z,w z) := by
      apply tendsto_nhds_unique hder
      exact (hcont.tendsto.comp ((tendsto_const_nhds (x := z)).prodMk_nhds ht)).congr
        (fun i => (hd i z hz).deriv.symm)
    rw [← he]
    exact ((hu.differentiableOn hD isOpen_ball).differentiableAt
      (isOpen_ball.mem_nhds hz')).hasDerivAt
  have dw : DifferentiableOn ℂ w (ball s R) :=
    fun z hz => (sol z hz).2.2.differentiableAt.differentiableWithinAt
  exact ⟨w,init,dw.analyticOnNhd isOpen_ball,sol,fun r hr v hv dv =>
    unique hf ha hb hv init dv (fun z hz => (sol z (ball_subset_ball hr hz)).2.2)⟩

end FourVolumes.EQ02.ComplexRadius
