import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.SpLatticeExample

namespace LocalUniformity.SpLatticeExample

open SpLatticeExampleSpec
open Set MeasureTheory intervalIntegral

noncomputable section

@[simp] private theorem one_x : (1 : U).x = 0 := rfl
@[simp] private theorem one_y : (1 : U).y = 0 := rfl
@[simp] private theorem one_w : (1 : U).w = 0 := rfl

@[simp] private theorem mul_x (g j : U) : (g * j).x = g.x + j.x := rfl
@[simp] private theorem mul_y (g j : U) : (g * j).y = g.y + j.y := rfl
@[simp] private theorem mul_w (g j : U) : (g * j).w = g.w + j.w + g.x * j.y := rfl

@[simp] private theorem inv_x (g : U) : g⁻¹.x = -g.x := rfl
@[simp] private theorem inv_y (g : U) : g⁻¹.y = -g.y := rfl
@[simp] private theorem inv_w (g : U) : g⁻¹.w = -g.w + g.x * g.y := rfl

private theorem smul_q (g j : U) : g • q j = q (g * j) := rfl

theorem matrixModel : matrixModelStatement := by
  refine ⟨?_, ?_, ?_⟩
  · intro g j e
    apply U.ext
    · exact congrFun (congrFun e 0) 1
    · exact congrFun (congrFun e 1) 2
    · exact congrFun (congrFun e 0) 2
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [toMatrix]
  · intro g k
    ext i j
    fin_cases i <;> fin_cases j <;> simp [toMatrix, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

private theorem integral_entries {g : U} (hg : g ∈ lattice) :
    (∃ i : ℤ, g.x = i) ∧ (∃ j : ℤ, g.y = j) ∧ (∃ k : ℤ, g.w = k) := by
  rcases hg with ⟨⟨i,j,k⟩, rfl⟩
  exact ⟨⟨i,rfl⟩, ⟨j,rfl⟩, ⟨k,rfl⟩⟩

private theorem z_add (t s : ℝ) : z (t+s) = z t * z s := by
  ext <;> simp [z]

private theorem z_comm (t : ℝ) (g : U) : z t * g = g * z t := by
  ext <;> simp [z, add_comm]

private theorem z_zero : z 0 = 1 := rfl

private theorem z_lattice (t : ℝ) : z t ∈ lattice ↔ ∃ n : ℤ, t = n := by
  refine ⟨fun e => (integral_entries e).2.2, ?_⟩
  rintro ⟨n,rfl⟩
  exact ⟨(0,0,n), by ext <;> simp [z]⟩

private theorem h_mem : h ∈ H ⊓ lattice := by
  refine ⟨?_, ⟨(1,0,0), ?_⟩⟩
  · change 2 * (0 : ℝ) = 0
    ring
  · ext <;> simp [h]

private theorem ha_rel : q (h * a) = z (1/2) • q a := by
  rw [smul_q]
  apply QuotientGroup.eq.mpr
  have e : (h * a)⁻¹ * (z (1/2) * a) = U.mk (-1) 0 0 := by
    ext <;> norm_num [h, a, z]
  rw [e]
  exact ⟨(-1,0,0), by ext <;> norm_num⟩

theorem algebra : algebraStatement := by
  have e : a⁻¹ * h * a = U.mk 1 0 (1/2) := by
    ext <;> norm_num [a, h]
  refine ⟨h_mem, e, ?_, z_add, z_comm, z_lattice, ha_rel⟩
  rw [e]
  intro hm
  obtain ⟨k, hk⟩ := (integral_entries hm).2.2
  change (1 : ℝ) / 2 = (k : ℝ) at hk
  have k0 : (0 : ℝ) < (k : ℝ) := by linarith
  have k1 : (k : ℝ) < (1 : ℝ) := by linarith
  exact (not_lt_of_ge (show (1 : ℤ) ≤ k by exact_mod_cast k0)) (by exact_mod_cast k1)

private theorem step_nonneg (g : U) : 0 ≤ step g := by
  unfold step size
  positivity

private theorem cost_nonneg (l : List U) : 0 ≤ cost l := by
  induction l with
  | nil => simp [cost]
  | cons g l ih => exact add_nonneg (step_nonneg g) ih

private theorem step_inv (g : U) : step g⁻¹ = step g := by
  simp only [step, inv_inv, min_comm]

private theorem inv_cost (l : List U) : cost (l.map Inv.inv).reverse = cost l := by
  simp [cost, List.map_map, Function.comp_def, step_inv]

private theorem cost_append (l m : List U) : cost (l ++ m) = cost l + cost m := by
  simp [cost]

private theorem costs_bdd (x y : X) : BddBelow (costs x y) :=
  ⟨0, fun _ ⟨l, _, e⟩ => e ▸ cost_nonneg l⟩

private theorem costs_nonempty (x y : X) : (costs x y).Nonempty := by
  induction x using QuotientGroup.induction_on with
  | _ g =>
    induction y using QuotientGroup.induction_on with
    | _ j =>
      refine ⟨cost [g * j⁻¹], [g * j⁻¹], ?_, rfl⟩
      simp only [List.prod_cons, List.prod_nil, mul_one, smul_q]
      rw [inv_mul_cancel_right]

private theorem distance_nonneg (x y : X) : 0 ≤ distance x y :=
  le_csInf (costs_nonempty x y) fun _ ⟨l, _, e⟩ => e ▸ cost_nonneg l

private theorem distance_le {l : List U} {x y : X} (e : l.prod • y = x) :
    distance x y ≤ cost l :=
  csInf_le (costs_bdd x y) ⟨l,e,rfl⟩

private theorem chain_factors (g j : U) (v : List U) :
    ∃ l : List U, l.prod * j = g ∧ cost l = chainCost g v j := by
  induction v generalizing g with
  | nil => exact ⟨[g * j⁻¹], by simp, by simp [cost, chainCost]⟩
  | cons u v ih =>
    obtain ⟨l, hl, hc⟩ := ih u
    refine ⟨(g * u⁻¹) :: l, ?_, ?_⟩
    · rw [List.prod_cons, mul_assoc, hl, inv_mul_cancel_right]
    · simpa [cost, chainCost] using congrArg (step (g * u⁻¹) + ·) hc

private theorem factors_chain (l : List U) (j : U) :
    ∃ v : List U, chainCost (l.prod * j) v j = cost l := by
  induction l with
  | nil => exact ⟨[], by simp [chainCost, cost, step, size]⟩
  | cons g l ih =>
    obtain ⟨v, hv⟩ := ih
    refine ⟨l.prod * j :: v, ?_⟩
    have e : (g * l.prod * j) * (l.prod * j)⁻¹ = g := by
      rw [mul_assoc g, mul_inv_cancel_right]
    rw [chainCost, List.prod_cons, e, hv]
    rfl

private theorem chain_bdd (g j : U) : BddBelow (range fun v => chainCost g v j) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨v, rfl⟩
  obtain ⟨l, _, e⟩ := chain_factors g j v
  change 0 ≤ chainCost g v j
  exact e ▸ cost_nonneg l

private theorem chain_nonneg (g j : U) : 0 ≤ chainDistance g j := by
  apply le_ciInf
  intro v
  obtain ⟨l, _, e⟩ := chain_factors g j v
  exact e ▸ cost_nonneg l

theorem metric : metricStatement := by
  constructor
  · intro x y w
    ext <;> simp [z]
  · intro x y
    let R := {r : ℝ | ∃ g j : U, q g = x ∧ q j = y ∧ r = chainDistance g j}
    have hR : R.Nonempty := ⟨_, x.out, y.out, QuotientGroup.out_eq' x,
      QuotientGroup.out_eq' y, rfl⟩
    have hb : BddBelow R := ⟨0, fun _ ⟨g,j,_,_,e⟩ => e ▸ chain_nonneg g j⟩
    apply le_antisymm
    · apply le_csInf hR
      rintro _ ⟨g,j,hg,hj,rfl⟩
      apply le_ciInf
      intro v
      obtain ⟨l, hl, hc⟩ := chain_factors g j v
      rw [← hc]
      apply distance_le
      rw [← hj, smul_q, hl, hg]
    · apply le_csInf (costs_nonempty x y)
      rintro _ ⟨l,hl,rfl⟩
      let j := y.out
      have hj : q j = y := QuotientGroup.out_eq' y
      have hg : q (l.prod * j) = x := by rw [← smul_q, hj, hl]
      obtain ⟨v,hv⟩ := factors_chain l j
      rw [← hv]
      exact (csInf_le hb ⟨_, j, hg, hj, rfl⟩).trans (ciInf_le (chain_bdd _ _) v)

private theorem distance_self (x : X) : distance x x = 0 :=
  le_antisymm (distance_le (l := []) (one_smul U x)) (distance_nonneg x x)

private theorem distance_comm (x y : X) : distance x y = distance y x := by
  unfold distance
  apply congrArg sInf
  suffices inclusion : ∀ x y : X, costs x y ⊆ costs y x by
    exact Subset.antisymm (inclusion x y) (inclusion y x)
  rintro x y r ⟨l,e,rfl⟩
  refine ⟨(l.map Inv.inv).reverse, ?_, (inv_cost l).symm⟩
  rw [← List.prod_inv_reverse, ← e, inv_smul_smul]

private theorem distance_lt_cost {x y : X} {r : ℝ} (hr : distance x y < r) :
    ∃ l : List U, l.prod • y = x ∧ cost l < r := by
  obtain ⟨_, ⟨l,e,rfl⟩, hl⟩ := exists_lt_of_csInf_lt (costs_nonempty x y) hr
  exact ⟨l,e,hl⟩

private theorem distance_triangle (x y v : X) : distance x v ≤ distance x y + distance y v := by
  by_contra! e
  let δ := (distance x v - (distance x y + distance y v)) / 2
  have hd : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨l,hl,bl⟩ := distance_lt_cost (x := x) (y := y) (lt_add_of_pos_right _ hd)
  obtain ⟨m,hm,bm⟩ := distance_lt_cost (x := y) (y := v) (lt_add_of_pos_right _ hd)
  have hx : (l ++ m).prod • v = x := by rw [List.prod_append, mul_smul, hm, hl]
  have bd := distance_le hx
  rw [cost_append] at bd
  dsimp [δ] at bl bm
  linarith

private theorem central_isometry (t : ℝ) (x y : X) :
    distance (z t • x) (z t • y) = distance x y := by
  unfold distance
  apply congrArg sInf
  ext r
  simp only [costs, mem_ofPred_eq]
  apply exists_congr
  intro l
  rw [← mul_smul, ← z_comm, mul_smul, smul_left_cancel_iff]

private theorem central_displacement (t s : ℝ) (x : X) :
    distance (z t • x) (z s • x) ≤ |t - s| := by
  have e : ([z (t-s)] : List U).prod • (z s • x) = z t • x := by
    simp only [List.prod_cons, List.prod_nil, mul_one, ← mul_smul, ← z_add, sub_add_cancel]
  have b := distance_le e
  change _ ≤ step (z (t-s)) + 0 at b
  rw [add_zero] at b
  exact b.trans (min_le_left _ _ |>.trans_eq (by simp [size, z]))

private theorem x_le_size (g : U) : |g.x| ≤ size g := le_max_left _ _

private theorem y_le_size (g : U) : |g.y| ≤ size g :=
  (le_max_left _ _).trans (le_max_right _ _)

private theorem w_le_size (g : U) : |g.w| ≤ size g :=
  (le_max_right _ _).trans (le_max_right _ _)

private theorem x_le_step (g : U) : |g.x| ≤ step g :=
  le_min (x_le_size g) (by simpa using x_le_size g⁻¹)

private theorem y_le_step (g : U) : |g.y| ≤ step g :=
  le_min (y_le_size g) (by simpa using y_le_size g⁻¹)

private theorem w_le_step (g : U) : |g.w| ≤ step g + (step g)^2 := by
  by_cases e : size g ≤ size g⁻¹
  · rw [step, min_eq_left e]
    exact (w_le_size g).trans (le_add_of_nonneg_right (sq_nonneg _))
  · have eg : |g⁻¹.w| ≤ step g := by
      rw [step, min_eq_right (le_of_not_ge e)]
      exact w_le_size g⁻¹
    calc
      |g.w| = |-g⁻¹.w + g.x * g.y| := by simp only [inv_w]; congr 1; ring
      _ ≤ |g⁻¹.w| + |g.x| * |g.y| := by simpa only [abs_neg, abs_mul] using abs_add_le (-g⁻¹.w) (g.x * g.y)
      _ ≤ step g + (step g)^2 := by
        rw [sq]
        exact add_le_add eg (mul_le_mul (x_le_step g) (y_le_step g) (abs_nonneg _) (step_nonneg g))

private theorem prod_bounds (l : List U) :
    |l.prod.x| ≤ cost l ∧ |l.prod.y| ≤ cost l ∧ |l.prod.w| ≤ cost l + (cost l)^2 := by
  induction l with
  | nil => simp [cost]
  | cons g l ih =>
    change |g.x + l.prod.x| ≤ step g + cost l ∧
        |g.y + l.prod.y| ≤ step g + cost l ∧
        |g.w + l.prod.w + g.x * l.prod.y| ≤ step g + cost l + (step g + cost l)^2
    refine ⟨(abs_add_le ..).trans (add_le_add (x_le_step g) ih.1),
      (abs_add_le ..).trans (add_le_add (y_le_step g) ih.2.1), ?_⟩
    calc
      _ ≤ (|g.w| + |l.prod.w|) + |g.x| * |l.prod.y| := by
        rw [← abs_mul]
        exact (abs_add_le ..).trans (add_le_add_left (abs_add_le ..) _)
      _ ≤ (step g + (step g)^2) + (cost l + (cost l)^2) + step g * cost l :=
        add_le_add (add_le_add (w_le_step g) ih.2.2)
          (mul_le_mul (x_le_step g) ih.2.1 (abs_nonneg _) (step_nonneg g))
      _ ≤ _ := by nlinarith [mul_nonneg (step_nonneg g) (cost_nonneg l)]

private theorem cos_pos_of_close (t : ℝ) (ht : distance (z t • q a) (q a) < 1/16) :
    0 < Real.cos (2 * Real.pi * t) := by
  obtain ⟨l, hl, hcost⟩ := distance_lt_cost ht
  have hm : (z t * a)⁻¹ * (l.prod * a) ∈ lattice := by
    apply QuotientGroup.eq.mp
    simpa only [smul_q] using hl.symm
  obtain ⟨⟨i,hi⟩, _, ⟨n,hn⟩⟩ := integral_entries hm
  have hx : l.prod.x = (i : ℝ) := by simpa [z, a] using hi
  obtain ⟨bx, _, bw⟩ := prod_bounds l
  have hix : |(i : ℝ)| < 1 := by rw [← hx]; linarith
  rw [← Int.cast_abs, ← Int.cast_one (R := ℝ), Int.cast_lt, Int.abs_lt_one_iff] at hix
  have hx0 : l.prod.x = 0 := by rw [hx, hix, Int.cast_zero]
  have hn' : l.prod.w - t = (n : ℝ) := by
    simpa [z, a, hx0, sub_eq_add_neg, add_comm] using hn
  have hwb : |l.prod.w| < 1/4 := by
    have hc2 : (cost l)^2 ≤ (1/16 : ℝ)^2 :=
      pow_le_pow_left₀ (cost_nonneg l) hcost.le 2
    linarith
  have et : t = l.prod.w - n := by linarith
  rw [et, mul_sub, mul_comm (2 * Real.pi) (n : ℝ), Real.cos_sub_int_mul_two_pi]
  apply Real.cos_pos_of_mem_Ioo
  have hh := abs_lt.mp hwb
  constructor
  · have hp := mul_lt_mul_of_pos_left hh.1 (show 0 < 2 * Real.pi by positivity)
    nlinarith
  · have hp := mul_lt_mul_of_pos_left hh.2 (show 0 < 2 * Real.pi by positivity)
    nlinarith

private def bump (x : X) : ℝ := max 0 (1/16 - distance x (q a))

private theorem bump_bounds (x : X) : 0 ≤ bump x ∧ bump x ≤ 1 := by
  unfold bump
  exact ⟨le_max_left _ _, max_le (by norm_num) (by linarith [distance_nonneg x (q a)])⟩

private theorem bump_vanish (x : X) (hx : 1/16 ≤ distance x (q a)) : bump x = 0 :=
  max_eq_left (sub_nonpos.mpr hx)

private theorem bump_lip (x y : X) : |bump x - bump y| ≤ distance x y := by
  have le_dir (x y : X) : bump x - bump y ≤ distance x y := by
    apply sub_le_iff_le_add.mpr
    apply max_le
    · linarith [(bump_bounds y).1, distance_nonneg x y]
    · have h := distance_triangle y x (q a)
      rw [distance_comm y x] at h
      have hb : 1/16 - distance y (q a) ≤ bump y := le_max_right _ _
      linarith
  exact abs_le.mpr ⟨by linarith [le_dir y x, distance_comm y x], le_dir x y⟩

private theorem bump_circle_continuous (x : X) : Continuous (fun t => bump (z t • x)) := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro t s
  simpa [Real.dist_eq] using (bump_lip (z t • x) (z s • x)).trans (central_displacement t s x)

private theorem bump_at_a : bump (q a) = 1/16 := by
  rw [bump, distance_self]
  norm_num

private theorem bump_cos (t : ℝ) (ht : bump (z t • q a) ≠ 0) :
    0 < Real.cos (2 * Real.pi * t) :=
  cos_pos_of_close t (lt_of_not_ge fun e => ht (bump_vanish _ e))

private theorem phase_add (s t : ℝ) :
    additivePhase (s + t) = additivePhase s * additivePhase t := by
  rw [additivePhase, additivePhase, additivePhase, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem phase_norm (t : ℝ) : ‖additivePhase t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private theorem phase_half : additivePhase (1/2) = -1 := by
  rw [additivePhase, show 2 * Real.pi * (1/2) = Real.pi by ring, Complex.exp_pi_mul_I]

private theorem phase_one : additivePhase 1 = 1 := by
  rw [show (1 : ℝ) = 1/2 + 1/2 by norm_num, phase_add, phase_half]
  norm_num

private theorem phase_neg_one : additivePhase (-1) = 1 := by
  have e := phase_add (-1) 1
  have ez : additivePhase (0 : ℝ) = 1 := by simp [additivePhase]
  simpa [phase_one, ez] using e.symm

private theorem central_period (x : X) : z 1 • x = x := by
  induction x using QuotientGroup.induction_on with
  | _ g =>
    rw [smul_q, z_comm]
    exact QuotientGroup.mk_mul_of_mem _ ((z_lattice 1).mpr ⟨1, by norm_num⟩)

private def integrand (x : X) (t : ℝ) : ℂ :=
  (bump (z t • x) : ℂ) * additivePhase (-t)

private theorem integrand_continuous (x : X) : Continuous (integrand x) := by
  have hc := Complex.continuous_ofReal.comp (bump_circle_continuous x)
  apply hc.mul
  unfold additivePhase
  fun_prop

private theorem integrand_periodic (x : X) : Function.Periodic (integrand x) 1 := by
  intro t
  rw [integrand, integrand, z_add, mul_smul, central_period,
    neg_add, phase_add, phase_neg_one, mul_one]

private theorem frequency (s : ℝ) (x : X) :
    project bump (z s • x) = additivePhase s * project bump x := by
  have hshift : ∀ t : ℝ, integrand (z s • x) t = additivePhase s * integrand x (t + s) := by
    intro t
    rw [integrand, integrand, ← mul_smul, ← z_add]
    rw [mul_left_comm, ← phase_add]
    congr 2
    ring
  change (∫ t in (0 : ℝ)..1, integrand (z s • x) t) =
    additivePhase s * ∫ t in (0 : ℝ)..1, integrand x t
  simp_rw [hshift]
  rw [intervalIntegral.integral_const_mul, integral_comp_add_right, zero_add, add_comm (1 : ℝ) s]
  simpa using congrArg (additivePhase s * ·) ((integrand_periodic x).intervalIntegral_add_eq s 0)

private theorem project_bound (x : X) : ‖project bump x‖ ≤ 1 := by
  unfold project
  have e := norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := 1) (C := 1)
    (f := integrand x) (fun t _ => by
      simpa [integrand, norm_mul, phase_norm, Real.norm_eq_abs, abs_of_nonneg (bump_bounds _).1]
        using (bump_bounds (z t • x)).2)
  simpa [integrand] using e

private theorem project_lip (x y : X) : ‖project bump x - project bump y‖ ≤ distance x y := by
  change ‖(∫ t in (0 : ℝ)..1, integrand x t) - (∫ t in (0 : ℝ)..1, integrand y t)‖ ≤ _
  rw [← integral_sub ((integrand_continuous x).intervalIntegrable ..)
    ((integrand_continuous y).intervalIntegrable ..)]
  have e := norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := distance x y)
    (f := fun t => integrand x t - integrand y t) (fun t _ => by
      simp only [integrand, ← sub_mul, ← Complex.ofReal_sub, norm_mul, phase_norm, mul_one,
        Complex.norm_real, Real.norm_eq_abs]
      simpa only [central_isometry] using bump_lip (z t • x) (z t • y))
  simpa using e

private theorem project_pos : 0 < (project bump (q a)).re := by
  change 0 < Complex.reCLM (∫ t in (0 : ℝ)..1, integrand (q a) t)
  rw [← Complex.reCLM.intervalIntegral_comp_comm ((integrand_continuous (q a)).intervalIntegrable 0 1)]
  have integrand_re (t : ℝ) :
      Complex.reCLM (integrand (q a) t) = bump (z t • q a) * Real.cos (2 * Real.pi * t) := by
    simp only [integrand, Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, additivePhase, Complex.exp_ofReal_mul_I_re,
      mul_neg, Real.cos_neg]
  apply integral_pos (by norm_num) ((Complex.reCLM.continuous.comp (integrand_continuous _)).continuousOn)
  · intro t _
    rw [Function.comp_apply, integrand_re]
    by_cases hb : bump (z t • q a) = 0
    · rw [hb, zero_mul]
    · exact mul_nonneg (bump_bounds _).1 (bump_cos t hb).le
  · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    rw [Function.comp_apply, integrand_re, z_zero, one_smul, bump_at_a]
    norm_num

private theorem project_lipschitzNorm : lipschitzNorm (project bump) ≤ 2 := by
  unfold lipschitzNorm
  have hs : (⨆ x, ‖project bump x‖) ≤ 1 := ciSup_le project_bound
  have hl : sInf {C : ℝ | 0 ≤ C ∧ ∀ x y, ‖project bump x - project bump y‖ ≤ C * distance x y} ≤ 1 :=
    csInf_le ⟨0, fun _ e => e.1⟩ ⟨zero_le_one, by simpa only [one_mul] using project_lip⟩
  linarith

theorem latticeExample : exampleStatement := by
  have ha : 0 < (bump (q a)) := by rw [bump_at_a]; norm_num
  have hh : project bump (q (h * a)) = -project bump (q a) := by
    rw [ha_rel, frequency, phase_half, neg_one_mul]
  refine ⟨bump, bump_bounds, ha, bump_vanish, bump_lip, bump_cos,
    frequency, project_bound, project_lip, project_lipschitzNorm, project_pos, hh, ?_⟩
  rintro ⟨f, hf⟩
  let hH : H := ⟨h, h_mem.1⟩
  have eq : (QuotientGroup.mk hH : H ⧸ lattice.subgroupOf H) = QuotientGroup.mk (1 : H) := by
    simpa only [one_mul] using QuotientGroup.mk_mul_of_mem (1 : H)
      (show hH ∈ lattice.subgroupOf H from h_mem.2)
  have ev := (hf hH).symm.trans ((congrArg f eq).trans (hf 1))
  change project bump (q (h * a)) = project bump (q (1 * a)) at ev
  rw [one_mul, hh] at ev
  have er := congrArg Complex.re ev
  rw [Complex.neg_re] at er
  linarith [project_pos]

end

end LocalUniformity.SpLatticeExample
