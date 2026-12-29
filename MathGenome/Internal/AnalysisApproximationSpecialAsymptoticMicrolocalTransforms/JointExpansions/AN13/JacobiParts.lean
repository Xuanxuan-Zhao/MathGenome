import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.Jacobi
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.JacobiParts
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

noncomputable section
open Polynomial Filter Set MeasureTheory
open scoped Topology
namespace JointExpansions.AN13

theorem jacobiDegreeLe (α β : ℝ) (n : ℕ) : (jacobi α β n).natDegree ≤ n := by
  unfold jacobi Specs.JointExpansions.AN13.jacobi
  refine natDegree_mul_le.trans ?_
  rw [natDegree_C, zero_add]
  refine natDegree_sum_le_of_forall_le _ _ fun j hj => natDegree_mul_le.trans ?_
  have hj' := Finset.mem_range.mp hj
  refine (Nat.add_le_add natDegree_mul_le (natDegree_pow_le)).trans ?_
  have hm : (X - 1 : ℝ[X]).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
  have hp : (X + 1 : ℝ[X]).natDegree ≤ 1 := (natDegree_add_le _ _).trans (by simp)
  rw [natDegree_C, zero_add, natDegree_pow]
  exact (Nat.add_le_add (Nat.mul_le_mul_left _ hm) (Nat.mul_le_mul_left _ hp)).trans (by simp; omega)

private def fall (a : ℝ) (k : ℕ) := ∏ i ∈ Finset.range k, (a - i)

private lemma powerDeriv (g : ℝ → ℝ) (d a : ℝ) (hg : ∀ x, HasDerivAt g d x)
    (k : ℕ) (x : ℝ) (hx : g x ≠ 0) :
    iteratedDeriv k (fun y => g y ^ a) x = d^k * fall a k * g x ^ (a - k) := by
  induction k generalizing x with
  | zero => simp [fall]
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have he : iteratedDeriv k (fun y => g y ^ a) =ᶠ[𝓝 x]
        fun y => d^k * fall a k * g y ^ (a - k) :=
      ((hg x).continuousAt.eventually_ne hx).mono fun y hy => ih y hy
    rw [he.deriv_eq, (((hg x).rpow_const (p := a - k) (.inl hx)).const_mul
      (d^k * fall a k)).deriv, pow_succ, Nat.cast_succ, ← sub_sub]
    simp only [fall, Finset.prod_range_succ]
    ring

private def term (a b : ℝ) (k j : ℕ) (x : ℝ) :=
  ((k.choose j : ℝ) * (-1)^j * fall a j * fall b (k-j)) *
    ((1-x) ^ (a-j) * (1+x) ^ (b-↑(k-j)))

private lemma expansion (α β : ℝ) (n k : ℕ) (x : ℝ) (hx : x ∈ Ioo (-1 : ℝ) 1) :
    iteratedDeriv k (jacobiRodriguesInput α β n) x =
    ∑ j ∈ Finset.range (k+1), term (n+α) (n+β) k j x := by
  have hl : 1 - x ≠ 0 := sub_ne_zero.mpr hx.2.ne'
  have hr : 1 + x ≠ 0 := by linarith [hx.1]
  have hf : ContDiffAt ℝ k (fun y : ℝ => (1-y) ^ ((n:ℝ)+α)) x :=
    (contDiffAt_const.sub contDiffAt_id).rpow_const_of_ne hl
  have hg : ContDiffAt ℝ k (fun y : ℝ => (1+y) ^ ((n:ℝ)+β)) x :=
    (contDiffAt_const.add contDiffAt_id).rpow_const_of_ne hr
  refine Eq.trans (Filter.EventuallyEq.iteratedDeriv_eq k ?_) ((iteratedDeriv_mul hf hg).trans ?_)
  · filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact ite_eq_left (show -1 < y ∧ y < 1 from hy)
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [powerDeriv (fun y => 1-y) (-1) _ (fun y => (hasDerivAt_id' y).const_sub 1) _ _ hl,
    powerDeriv (fun y => 1+y) 1 _ (fun y => (hasDerivAt_id' y).const_add 1) _ _ hr, one_pow]
  unfold term
  ring

private lemma powersInt (a b : ℝ) (ha : -1 < a) (hb : -1 < b) :
    IntervalIntegrable (fun x : ℝ => (1-x)^a * (1+x)^b) volume (-1) 1 := by
  apply IntervalIntegrable.trans (b := 0)
  · have h := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) hb).comp_add_left 1
    norm_num at h
    apply h.continuousOn_mul
    rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 0)]
    exact (continuousOn_const.sub continuousOn_id).rpow_const fun x hx =>
      .inl (by change 1-x ≠ 0; linarith [hx.2])
  · have h := (intervalIntegral.intervalIntegrable_rpow' (a := 1) (b := 0) ha).comp_sub_left 1
    norm_num at h
    apply h.mul_continuousOn
    rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)]
    exact (continuousOn_const.add continuousOn_id).rpow_const fun x hx =>
      .inl (by change 1+x ≠ 0; linarith [hx.1])

theorem jacobiDerivIntegrable (α β : ℝ) (n : ℕ) (ha : -1 < α) (hb : -1 < β)
    (k : ℕ) (hk : k ≤ n) :
    IntervalIntegrable (iteratedDeriv k (jacobiRodriguesInput α β n)) volume (-1) 1 := by
  refine (IntervalIntegrable.sum (Finset.range (k+1)) (f := term (n+α) (n+β) k) ?_).congr_uIoo ?_
  · intro j hj
    have hj' : j ≤ n := (Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans hk
    exact (powersInt _ _ (by linarith [Nat.cast_le (α := ℝ) |>.mpr hj'])
      (by linarith [Nat.cast_le (α := ℝ) |>.mpr ((Nat.sub_le k j).trans hk)])).const_mul _
  · rw [uIoo_of_le (by norm_num : (-1:ℝ) ≤ 1)]
    intro x hx
    rw [Finset.sum_apply, expansion α β n k x hx]

theorem jacobiDerivLimits (α β : ℝ) (n : ℕ) (ha : -1 < α) (hb : -1 < β)
    (k : ℕ) (hk : k < n) :
    Tendsto (iteratedDeriv k (jacobiRodriguesInput α β n)) (𝓝[>] (-1)) (𝓝 0) ∧
    Tendsto (iteratedDeriv k (jacobiRodriguesInput α β n)) (𝓝[<] 1) (𝓝 0) := by
  let S := fun x => ∑ j ∈ Finset.range (k+1), term (n+α) (n+β) k j x
  have lim (z : ℝ) (hz : z = -1 ∨ z = 1) : Tendsto S (𝓝 z) (𝓝 0) := by
    suffices Tendsto S (𝓝 z) (𝓝 (∑ _j ∈ Finset.range (k+1), (0:ℝ))) by simpa
    apply tendsto_finsetSum
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have h1 : 0 < (n:ℝ)+α-j := by
      have h : (j:ℝ)+1 ≤ n := by exact_mod_cast (show j+1 ≤ n by omega)
      linarith
    have h2 : 0 < (n:ℝ)+β-↑(k-j) := by
      have h : ((k-j:ℕ):ℝ)+1 ≤ n := by exact_mod_cast (show k-j+1 ≤ n by omega)
      linarith
    have hc : Continuous (term (n+α) (n+β) k j) :=
      continuous_const.mul (((continuous_const.sub continuous_id').rpow_const
        (fun _ => .inr h1.le)).mul ((continuous_const.add continuous_id').rpow_const
          (fun _ => .inr h2.le)))
    have he : term (n+α) (n+β) k j z = 0 := by
      rcases hz with rfl | rfl <;> simp [term, Real.zero_rpow h1.ne', Real.zero_rpow h2.ne']
    exact he ▸ hc.tendsto z
  constructor
  · apply ((lim _ (.inl rfl)).mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (-1:ℝ) < 1)] with x hx
    exact (expansion α β n k x hx).symm
  · apply ((lim _ (.inr rfl)).mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1:ℝ) < 1)] with x hx
    exact (expansion α β n k x hx).symm

private lemma fall_eq (a : ℝ) (j : ℕ) :
    fall a j = (j.factorial : ℝ) * realBinom a j := by
  unfold fall realBinom Specs.JointExpansions.AN13.realBinom
  field_simp

private lemma sign_cancel (j : ℕ) : (-1:ℝ)^j * (-1)^j = 1 := by
  rw [← mul_pow]
  norm_num

private lemma scaled (α β : ℝ) (n : ℕ) (x : ℝ) (hx : x ∈ Ioo (-1 : ℝ) 1) :
    (2^n * (n.factorial : ℝ)) * (jacobi α β n).eval x * jacobiWeight α β x =
      (-1 : ℝ)^n * iteratedDeriv n (jacobiRodriguesInput α β n) x := by
  rw [expansion α β n n x hx]
  unfold jacobi Specs.JointExpansions.AN13.jacobi jacobiWeight Specs.JointExpansions.AN13.jacobiWeight
  rw [ite_eq_left (show -1 < x ∧ x < 1 from hx), eval_mul, eval_C, eval_finsetSum,
    Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hc : (n.choose j : ℝ) * j.factorial * (n-j).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial h
  have hs : (-1:ℝ)^n * (-1)^j = (-1)^(n-j) := by
    calc
      _ = ((-1:ℝ)^(n-j) * (-1)^j) * (-1)^j := by rw [← pow_add _ (n-j) j, Nat.sub_add_cancel h]
      _ = _ := by rw [mul_assoc, sign_cancel, mul_one]
  have hl : 1 - x ≠ 0 := sub_ne_zero.mpr hx.2.ne'
  have hr : 1 + x ≠ 0 := by linarith [hx.1]
  simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_add, eval_X, eval_one, term, fall_eq]
  rw [show (n:ℝ)+α-j = α+↑(n-j) by rw [Nat.cast_sub h]; ring,
      show (n:ℝ)+β-↑(n-j) = β+j by rw [Nat.cast_sub h]; ring,
      Real.rpow_add_natCast hl, Real.rpow_add_natCast hr,
      show x-1 = -1*(1-x) by ring, mul_pow, add_comm x 1, ← hs, ← hc]
  field_simp
  <;> ring

theorem jacobiRodrigues (α β : ℝ) (n : ℕ) (_ha : -1 < α) (_hb : -1 < β)
    (x : ℝ) (hx : x ∈ Ioo (-1 : ℝ) 1) :
    (jacobi α β n).eval x = (-1 : ℝ)^n / (2^n * (n.factorial : ℝ) * jacobiWeight α β x) *
      iteratedDeriv n (jacobiRodriguesInput α β n) x := by
  have hw : 0 < jacobiWeight α β x := by
    unfold jacobiWeight Specs.JointExpansions.AN13.jacobiWeight
    rw [ite_eq_left (show -1 < x ∧ x < 1 from hx)]
    exact mul_pos (Real.rpow_pos_of_pos (sub_pos.mpr hx.2) _)
      (Real.rpow_pos_of_pos (by linarith [hx.1]) _)
  rw [div_mul_eq_mul_div, eq_div_iff (by positivity), ← scaled α β n x hx]
  ring

private lemma inputHasDeriv (α β : ℝ) (n k : ℕ) (x : ℝ) (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (iteratedDeriv k (jacobiRodriguesInput α β n))
      (iteratedDeriv (k+1) (jacobiRodriguesInput α β n) x) x := by
  rw [iteratedDeriv_succ]
  apply DifferentiableAt.hasDerivAt
  refine DifferentiableAt.congr_of_eventuallyEq
    (f := fun y => ∑ j ∈ Finset.range (k+1), term (n+α) (n+β) k j y) ?_ ?_
  · apply DifferentiableAt.fun_sum
    intro j _
    have hl : 1 - x ≠ 0 := sub_ne_zero.mpr hx.2.ne'
    have hr : 1 + x ≠ 0 := by linarith [hx.1]
    exact differentiableAt_const _ |>.mul
      ((((differentiableAt_const _).sub differentiableAt_id).rpow_const (.inl hl)).mul
        (((differentiableAt_const _).add differentiableAt_id).rpow_const (.inl hr)))
  · filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact expansion α β n k y hy

private lemma partsStep (α β : ℝ) (n : ℕ) (ha : -1 < α) (hb : -1 < β)
    (k : ℕ) (hk : k < n) (q : ℝ[X]) :
    (∫ x in (-1 : ℝ)..1, q.eval x * iteratedDeriv (k+1) (jacobiRodriguesInput α β n) x) =
      -(∫ x in (-1 : ℝ)..1, (derivative q).eval x *
        iteratedDeriv k (jacobiRodriguesInput α β n) x) := by
  let F := jacobiRodriguesInput α β n
  have cont (p : ℝ[X]) : Continuous (fun x => p.eval x) :=
    continuous_iff_continuousAt.mpr fun x => (p.hasDerivAt x).continuousAt
  have h₁ := (jacobiDerivIntegrable α β n ha hb k hk.le).continuousOn_mul
    (cont (derivative q)).continuousOn
  have h₂ := (jacobiDerivIntegrable α β n ha hb (k+1) hk).continuousOn_mul
    (cont q).continuousOn
  obtain ⟨hl,hr⟩ := jacobiDerivLimits α β n ha hb k hk
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
    (f := fun x => q.eval x * iteratedDeriv k F x)
    (by norm_num : (-1:ℝ) < 1)
    (fun x hx => (q.hasDerivAt x).mul (inputHasDeriv α β n k x hx))
    (h₁.add h₂)
    (((cont q).continuousWithinAt).tendsto.mul hl)
    (((cont q).continuousWithinAt).tendsto.mul hr)
  rw [intervalIntegral.integral_add h₁ h₂, mul_zero, mul_zero, sub_zero] at eq
  exact eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans eq)

private lemma partsIter (α β : ℝ) (n : ℕ) (ha : -1 < α) (hb : -1 < β)
    (k : ℕ) (hk : k ≤ n) (q : ℝ[X]) :
    (∫ x in (-1 : ℝ)..1, q.eval x * iteratedDeriv k (jacobiRodriguesInput α β n) x) =
      (-1:ℝ)^k * ∫ x in (-1 : ℝ)..1, ((derivative^[k]) q).eval x *
        jacobiRodriguesInput α β n x := by
  induction k generalizing q with
  | zero => simp
  | succ k ih =>
    rw [partsStep α β n ha hb k hk q, ih (Nat.le_of_succ_le hk),
      Function.iterate_succ_apply, pow_succ]
    ring

theorem jacobiParts (α β : ℝ) (n : ℕ) (ha : -1 < α) (hb : -1 < β) (q : ℝ[X]) :
    (∫ x in (-1 : ℝ)..1, q.eval x * (jacobi α β n).eval x * jacobiWeight α β x) =
      (2^n * (n.factorial : ℝ))⁻¹ *
        ∫ x in (-1 : ℝ)..1, ((derivative^[n]) q).eval x * jacobiRodriguesInput α β n x := by
  have h : 2^n * (n.factorial : ℝ) ≠ 0 := by positivity
  apply (mul_right_inj' h).mp
  rw [← mul_assoc, mul_inv_cancel₀ h, one_mul, ← intervalIntegral.integral_const_mul]
  calc
    _ = ∫ x in (-1 : ℝ)..1, (-1:ℝ)^n *
        (q.eval x * iteratedDeriv n (jacobiRodriguesInput α β n) x) := by
      apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
      intro x hx
      dsimp
      rw [mul_left_comm ((-1:ℝ)^n), ← scaled α β n x hx]
      ring
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, partsIter α β n ha hb n le_rfl,
        ← mul_assoc, sign_cancel, one_mul]

end JointExpansions.AN13
