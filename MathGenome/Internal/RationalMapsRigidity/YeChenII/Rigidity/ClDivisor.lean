import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClDivisor
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClProjective
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Ram
import Batteries.Tactic.OpenPrivate

noncomputable section

namespace YeChenII

open D12Complex Polynomial Filter ClDivisorSpec
open scoped Topology
set_option maxHeartbeats 600000
open private eval_reflect_dehom coeff_dehomogenize_at from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Ram
open private coeff_dehomogenize natDegree_dehomogenize_le from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Homogeneous

def homogeneousIterate : ClDivisorSpec.homogeneousIterate_type := @ClDivisorSpec.homogeneousIterate
def fixedPointForm : ClDivisorSpec.fixedPointForm_type := @ClDivisorSpec.fixedPointForm
def fixedPointMultiplier : ClDivisorSpec.fixedPointMultiplier_type := ClDivisorSpec.fixedPointMultiplier
def projectiveDiscriminant : ClDivisorSpec.projectiveDiscriminant_type :=
  @ClDivisorSpec.projectiveDiscriminant
def powerMapPair : ClDivisorSpec.powerMapPair_type := ClDivisorSpec.powerMapPair

private theorem eval_reflectedForm {d : ℕ} (A : BinaryForm d) (w : ℂ) :
    ((dehomogenize A).reflect d).eval w = RatdefsSpec.evalBinaryForm A 1 w :=
  eval_reflect_dehom A w

private theorem eval_cast_pair {a b : ℕ} (h : a = b) (M : HomogeneousPair a) (x y : ℂ) :
    (RatdefsSpec.evalBinaryForm (h ▸ M : HomogeneousPair b).1 x y,
      RatdefsSpec.evalBinaryForm (h ▸ M : HomogeneousPair b).2 x y) =
    (RatdefsSpec.evalBinaryForm M.1 x y, RatdefsSpec.evalBinaryForm M.2 x y) := by
  subst b
  rfl

private theorem eval_homogenize_monomial {d k : ℕ} (hk : k ≤ d) (c x y : ℂ) :
    RatdefsSpec.evalBinaryForm (homogenize d (monomial k c)) x y = c * (x ^ k * y ^ (d - k)) := by
  change (∑ i : Fin (d + 1), (monomial k c).coeff i * (x ^ (i : ℕ) * y ^ (d - (i : ℕ)))) = _
  rw [Finset.sum_eq_single ⟨k, by omega⟩]
  · simp
  · intro j _ hj
    rw [coeff_monomial, ite_eq_right (fun h => hj (Fin.ext h.symm)), zero_mul]
  · simp

private theorem iterate_succ_forms {d : ℕ} (M : HomogeneousPair d) (n : ℕ) (x y : ℂ) :
    (RatdefsSpec.evalBinaryForm (ClDivisorSpec.homogeneousIterate M (n + 1)).1 x y,
      RatdefsSpec.evalBinaryForm (ClDivisorSpec.homogeneousIterate M (n + 1)).2 x y) =
    (RatdefsSpec.evalBinaryForm M.1 (RatdefsSpec.evalBinaryForm (ClDivisorSpec.homogeneousIterate M n).1 x y)
      (RatdefsSpec.evalBinaryForm (ClDivisorSpec.homogeneousIterate M n).2 x y),
     RatdefsSpec.evalBinaryForm M.2 (RatdefsSpec.evalBinaryForm (ClDivisorSpec.homogeneousIterate M n).1 x y)
      (RatdefsSpec.evalBinaryForm (ClDivisorSpec.homogeneousIterate M n).2 x y)) := by
  rw [ClDivisorSpec.homogeneousIterate]
  rw [eval_cast_pair]
  exact Prod.ext (eval_substituteBinaryForm _ _ _ _) (eval_substituteBinaryForm _ _ _ _)

private theorem eval_iterate_zero {d : ℕ} (M : HomogeneousPair d) (x y : ℂ) :
    (RatdefsSpec.evalBinaryForm (ClDivisorSpec.homogeneousIterate M 0).1 x y,
      RatdefsSpec.evalBinaryForm (ClDivisorSpec.homogeneousIterate M 0).2 x y) = (x, y) := by
  change (RatdefsSpec.evalBinaryForm (homogenize 1 X) x y, RatdefsSpec.evalBinaryForm (homogenize 1 1) x y) = _
  rw [← monomial_one_one_eq_X, ← monomial_zero_one]
  rw [eval_homogenize_monomial (by decide : 1 ≤ 1),
    eval_homogenize_monomial (by decide : 0 ≤ 1)]
  simp

private theorem pair_ne_zero_iff (x y : ℂ) : (x, y) ≠ 0 ↔ x ≠ 0 ∨ y ≠ 0 := by
  classical
  by_cases hx : x = 0 <;> simp [Prod.ext_iff, hx]

private theorem representative_ne_zero (p : DiskSpec.S) : RatdefsSpec.sphereRepresentative p ≠ 0 := by
  induction p using OnePoint.rec with
  | infty => exact (pair_ne_zero_iff 1 0).2 (Or.inl one_ne_zero)
  | coe z => exact (pair_ne_zero_iff z 1).2 (Or.inr one_ne_zero)

theorem homogeneousIterate_represents : ClDivisorSpec.homogeneousIterate_represents_type := by
  intro d M n
  have ha : ∀ k, RatdefsSpec.IsAdmissible (ClDivisorSpec.homogeneousIterate M.val k) := by
    intro k
    induction k with
    | zero =>
      intro x y hxy
      exact (pair_ne_zero_iff _ _).1 (by simpa only [eval_iterate_zero] using hxy)
    | succ k ih =>
      intro x y hxy
      have h := (pair_ne_zero_iff _ _).2 (ih x y hxy)
      apply (pair_ne_zero_iff _ _).1
      rw [iterate_succ_forms]
      exact (pair_ne_zero_iff _ _).2 (M.property _ _ h)
  refine ⟨ha n, ?_⟩
  induction n with
  | zero =>
    funext p
    let v := RatdefsSpec.sphereRepresentative p
    change RatdefsSpec.projectivePoint (RatdefsSpec.evalBinaryForm (ClDivisorSpec.homogeneousIterate M.val 0).1 v.1 v.2)
      (RatdefsSpec.evalBinaryForm (ClDivisorSpec.homogeneousIterate M.val 0).2 v.1 v.2) = p
    have h := congrArg (fun v : ℂ × ℂ => RatdefsSpec.projectivePoint v.1 v.2)
      (eval_iterate_zero M.val (RatdefsSpec.sphereRepresentative p).1 (RatdefsSpec.sphereRepresentative p).2)
    refine h.trans ?_
    induction p using OnePoint.rec with
    | infty =>
      change RatdefsSpec.projectivePoint 1 0 = _
      simp [RatdefsSpec.projectivePoint, DiskSpec.sphereInfty, D12Complex.sphereInfty]
    | coe z =>
      change RatdefsSpec.projectivePoint z 1 = _
      simp [RatdefsSpec.projectivePoint, DiskSpec.sphereFinite, D12Complex.sphereFinite]
  | succ n ih =>
    funext p
    rw [Function.iterate_succ', Function.comp_apply, ← ih]
    let x := (RatdefsSpec.sphereRepresentative p).1
    let y := (RatdefsSpec.sphereRepresentative p).2
    let u := RatdefsSpec.evalBinaryForm (ClDivisorSpec.homogeneousIterate M.val n).1 x y
    let v := RatdefsSpec.evalBinaryForm (ClDivisorSpec.homogeneousIterate M.val n).2 x y
    change RatdefsSpec.projectivePoint _ _ = RatdefsSpec.evalHomogeneousPair M (RatdefsSpec.projectivePoint u v)
    rw [evalHomogeneousPair_projectivePoint M u v
      ((pair_ne_zero_iff u v).2 (ha n x y (representative_ne_zero p)))]
    exact congrArg (fun w : ℂ × ℂ => RatdefsSpec.projectivePoint w.1 w.2)
      (iterate_succ_forms M.val n x y)

private theorem dehom_fixedPointForm {m : ℕ} (M : HomogeneousPair m) :
    dehomogenize (ClDivisorSpec.fixedPointForm M) = dehomogenize M.1 - X * dehomogenize M.2 := by
  apply dehomogenize_homogenize
  refine (max_self (m + 1)) ▸ natDegree_sub_le_of_le (m := m + 1) (n := m + 1) ?_ ?_
  · exact (natDegree_dehomogenize_le M.1).trans (Nat.le_succ _)
  · apply natDegree_mul_le.trans
    rw [natDegree_X, add_comm]
    exact Nat.add_le_add_right (natDegree_dehomogenize_le M.2) 1

private theorem eval_form_at_infty {m : ℕ} (P : BinaryForm m) :
    RatdefsSpec.evalBinaryForm P 1 0 = P (Fin.last m) := by
  change (∑ i : Fin (m + 1), P i * (1 ^ (i : ℕ) * 0 ^ (m - (i : ℕ)))) = _
  rw [Finset.sum_eq_single (Fin.last m)]
  · simp
  · intro j _ hj
    have : m - (j : ℕ) ≠ 0 := by
      have hlt := j.isLt
      have hne : (j : ℕ) ≠ m := fun h => hj (Fin.ext h)
      omega
    simp [zero_pow this]
  · simp

theorem fixedPointForm_equation : ClDivisorSpec.fixedPointForm_equation_type := by
  intro m M x y
  by_cases hy : y = 0
  · subst y
    have hcoeff : ClDivisorSpec.fixedPointForm M (Fin.last (m + 1)) = - M.2 (Fin.last m) := by
      have h := congrArg (fun P : ℂ[X] => P.coeff (m + 1)) (dehom_fixedPointForm M)
      rw [coeff_dehomogenize_at (ClDivisorSpec.fixedPointForm M) (Nat.le_refl _), coeff_sub,
        coeff_X_mul, coeff_eq_zero_of_natDegree_lt
          ((natDegree_dehomogenize_le M.1).trans_lt (Nat.lt_succ_self m)),
        coeff_dehomogenize_at M.2 (Nat.le_refl _), zero_sub] at h
      exact h
    have hscale (k : ℕ) (A : BinaryForm k) :
        RatdefsSpec.evalBinaryForm A x 0 = x ^ k * A (Fin.last k) := by
      have h := evalBinaryForm_scale A x 1 0
      simpa [eval_form_at_infty] using h
    rw [hscale, hscale, hscale, hcoeff, pow_succ]
    ring
  · have hscale (k : ℕ) (A : BinaryForm k) :
        RatdefsSpec.evalBinaryForm A x y = y ^ k * (dehomogenize A).eval (x / y) := by
      simpa [mul_div_cancel₀ x hy, ← eval_dehomogenize] using
        (evalBinaryForm_scale A y (x / y) 1)
    rw [hscale, hscale, hscale, dehom_fixedPointForm, eval_sub, eval_mul, eval_X, pow_succ]
    field_simp

theorem fixedPointForm_ne_zero : ClDivisorSpec.fixedPointForm_ne_zero_type := by
  intro m hm M h
  have hp := dehom_fixedPointForm M.val
  rw [h] at hp
  have hz : dehomogenize (0 : BinaryForm (m + 1)) = 0 := by
    simp [dehomogenize, HomogeneousSpec.dehomogenize]
  rw [hz, eq_comm, sub_eq_zero] at hp
  obtain ⟨hq, hc, hd⟩ := (admissible_iff_dehomogenize (by omega) M.val).1 M.property
  have hu := hc.symm.isUnit_of_dvd (show dehomogenize M.val.2 ∣ dehomogenize M.val.1 by
    rw [hp]
    exact dvd_mul_left _ _)
  have hqdeg := natDegree_eq_zero_of_isUnit hu
  rw [hp, natDegree_mul X_ne_zero hq, natDegree_X, hqdeg] at hd
  omega

private theorem reflect_fixedPointForm {m : ℕ} (M : HomogeneousPair m) :
    (dehomogenize (ClDivisorSpec.fixedPointForm M)).reflect (m + 1) =
      X * (dehomogenize M.1).reflect m - (dehomogenize M.2).reflect m := by
  apply Polynomial.funext
  intro w
  rw [eval_reflectedForm, fixedPointForm_equation]
  simp [eval_reflectedForm, mul_comm]

private theorem dehom_ne_zero {m : ℕ} {P : BinaryForm m} (hP : P ≠ 0) :
    dehomogenize P ≠ 0 := by
  intro h
  apply hP
  funext i
  rw [← coeff_dehomogenize P i, h]
  simp

private theorem reflect_dehom_ne_zero {m : ℕ} {P : BinaryForm m} (hP : P ≠ 0) :
    (dehomogenize P).reflect m ≠ 0 := by
  intro h
  apply dehom_ne_zero hP
  simpa [reflect_reflect] using congrArg (fun Q : ℂ[X] => Q.reflect m) h

private theorem root_deriv_quotient (U V : ℂ[X]) (a : ℂ) (hV : V.eval a ≠ 0)
    (hfix : U.eval a = a * V.eval a) :
    (U - X * V).derivative.eval a = 0 ↔
      deriv (fun z => U.eval z / V.eval z) a = 1 := by
  have he := ((U.hasDerivAt a).div (V.hasDerivAt a) hV).deriv
  change deriv (fun z => U.eval z / V.eval z) a = _ at he
  rw [he]
  simp only [derivative_sub, derivative_mul, derivative_X, one_mul, eval_sub, eval_add,
    eval_mul, eval_X, div_eq_iff (pow_ne_zero 2 hV), hfix]
  rw [sub_eq_zero]
  constructor <;> intro h
  · linear_combination V.eval a * h
  · apply (mul_right_cancel₀ hV)
    linear_combination h

private theorem finite_input (z : ℂ) : RatdefsSpec.projectivePoint z 1 = sphereFinite z := by
  simp [RatdefsSpec.projectivePoint]

private theorem reciprocal_input (w : ℂ) :
    RatdefsSpec.projectivePoint 1 w = infinityParametrization w := by
  by_cases hw : w = 0 <;>
    simp [RatdefsSpec.projectivePoint, infinityParametrization, hw,
      DiskSpec.sphereFinite, DiskSpec.sphereInfty, sphereFinite, sphereInfty, one_div]

private theorem finite_output (x y : ℂ) (hy : y ≠ 0) :
    D12Complex.finiteChart (RatdefsSpec.projectivePoint x y) = x / y := by
  simp only [RatdefsSpec.projectivePoint, ite_eq_right hy]
  rfl

private theorem reciprocal_output (x y : ℂ) (_hx : x ≠ 0) :
    D12Complex.infinityChart (RatdefsSpec.projectivePoint x y) = y / x := by
  by_cases hy : y = 0 <;>
    simp [RatdefsSpec.projectivePoint, D12Complex.infinityChart,
      infinityCoordinate, hy, DiskSpec.sphereFinite, DiskSpec.sphereInfty,
      D12Complex.sphereFinite, D12Complex.sphereInfty, inv_div]

private theorem degreeCoordinate_finite (z : ℂ) :
    DegreeDefsSpec.degreeCoordinate (sphereFinite z) = .finite := by
  simp [DegreeDefsSpec.degreeCoordinate, sphereFinite,
    DiskSpec.sphereInfty, D12Complex.sphereFinite, D12Complex.sphereInfty]

private theorem degreeCoordinate_infty :
    DegreeDefsSpec.degreeCoordinate sphereInfty = .reciprocal := by
  simp [DegreeDefsSpec.degreeCoordinate, sphereInfty, DiskSpec.sphereInfty]

private theorem evaluate_pair_finite {m : ℕ} (M : AdmissiblePair m) (z : ℂ) :
    RatdefsSpec.evalHomogeneousPair M (sphereFinite z) =
      RatdefsSpec.projectivePoint ((dehomogenize M.val.1).eval z) ((dehomogenize M.val.2).eval z) := by
  rw [← finite_input, evalHomogeneousPair_projectivePoint _ _ _ ((pair_ne_zero_iff z 1).2
    (Or.inr one_ne_zero)), eval_dehomogenize, eval_dehomogenize]

private theorem evaluate_pair_reciprocal {m : ℕ} (M : AdmissiblePair m) (w : ℂ) :
    RatdefsSpec.evalHomogeneousPair M (infinityParametrization w) =
      RatdefsSpec.projectivePoint (((dehomogenize M.val.1).reflect m).eval w)
        (((dehomogenize M.val.2).reflect m).eval w) := by
  rw [← reciprocal_input, evalHomogeneousPair_projectivePoint _ _ _ ((pair_ne_zero_iff 1 w).2
    (Or.inl one_ne_zero)), eval_reflectedForm, eval_reflectedForm]

theorem fixedPointForm_divisor : ClDivisorSpec.fixedPointForm_divisor_type := by
  intro m hm M p
  let R := ClDivisorSpec.fixedPointForm M.val
  have hR : R ≠ 0 := fixedPointForm_ne_zero hm M
  induction p using OnePoint.rec with
  | coe a =>
    let P := dehomogenize M.val.1
    let Q := dehomogenize M.val.2
    have hre : dehomogenize R = P - X * Q := dehom_fixedPointForm M.val
    have hf : (dehomogenize R).eval a = 0 ↔ RatdefsSpec.evalHomogeneousPair M (sphereFinite a) = sphereFinite a := by
      rw [hre, eval_sub, eval_mul, eval_X, sub_eq_zero, evaluate_pair_finite]
      change _ ↔ RatdefsSpec.projectivePoint (P.eval a) (Q.eval a) = _
      by_cases hq : Q.eval a = 0
      · have hp : P.eval a ≠ 0 := by
          have h := M.property a 1 ((pair_ne_zero_iff a 1).2 (Or.inr one_ne_zero))
          rw [← eval_dehomogenize, ← eval_dehomogenize] at h
          exact h.resolve_right (not_not_intro hq)
        simp [RatdefsSpec.projectivePoint, hq, hp,
          sphereFinite, D12Complex.sphereFinite, DiskSpec.sphereInfty, D12Complex.sphereInfty]
      · simp [RatdefsSpec.projectivePoint, hq, sphereFinite,
          DiskSpec.sphereFinite, D12Complex.sphereFinite, div_eq_iff hq]
    change (0 < (dehomogenize R).rootMultiplicity a ↔ _) ∧
      (1 < (dehomogenize R).rootMultiplicity a ↔ _)
    rw [rootMultiplicity_pos (dehom_ne_zero hR), one_lt_rootMultiplicity_iff_isRoot (dehom_ne_zero hR)]
    change ((dehomogenize R).eval a = 0 ↔ _) ∧
      ((dehomogenize R).eval a = 0 ∧ (dehomogenize R).derivative.eval a = 0 ↔ _)
    rw [hf]
    refine ⟨Iff.rfl, and_congr_right fun hfix => ?_⟩
    have hq : Q.eval a ≠ 0 := by
      intro h
      have he := hfix
      rw [evaluate_pair_finite] at he
      simp [RatdefsSpec.projectivePoint, show (dehomogenize M.val.2).eval a = 0 from h,
        sphereFinite, D12Complex.sphereFinite,
        DiskSpec.sphereInfty, D12Complex.sphereInfty] at he
    have hlocal : (fun z => D12Complex.finiteChart (RatdefsSpec.evalHomogeneousPair M (sphereFinite z)))
        =ᶠ[𝓝 a] fun z => P.eval z / Q.eval z := by
      filter_upwards [Q.continuous.continuousAt.eventually_ne hq] with z hz
      rw [evaluate_pair_finite]
      exact finite_output _ _ hz
    have he : P.eval a = a * Q.eval a := by
      simpa [hre, eval_sub, eval_mul, eval_X, sub_eq_zero] using hf.mpr hfix
    change _ ↔ fixedPointMultiplier (RatdefsSpec.evalHomogeneousPair M) (sphereFinite a) = 1
    unfold fixedPointMultiplier ClDivisorSpec.fixedPointMultiplier
    rw [degreeCoordinate_finite]
    change _ ↔ deriv (fun z => D12Complex.finiteChart
      (RatdefsSpec.evalHomogeneousPair M (sphereFinite z))) a = 1
    rw [hlocal.deriv_eq, hre]
    exact root_deriv_quotient P Q a hq he
  | infty =>
    let P := (dehomogenize M.val.1).reflect m
    let Q := (dehomogenize M.val.2).reflect m
    let T := (dehomogenize R).reflect (m + 1)
    have hre : T = X * P - Q := reflect_fixedPointForm M.val
    have hval : RatdefsSpec.evalHomogeneousPair M sphereInfty = RatdefsSpec.projectivePoint (P.eval 0) (Q.eval 0) := by
      simpa [infinityParametrization, DiskSpec.sphereInfty, sphereInfty] using evaluate_pair_reciprocal M 0
    have hf : T.eval 0 = 0 ↔ RatdefsSpec.evalHomogeneousPair M sphereInfty = sphereInfty := by
      rw [hval, hre]
      simp [RatdefsSpec.projectivePoint, DiskSpec.sphereInfty,
        DiskSpec.sphereFinite, sphereInfty, D12Complex.sphereFinite, D12Complex.sphereInfty]
    have hT : T ≠ 0 := reflect_dehom_ne_zero hR
    change (0 < T.rootMultiplicity 0 ↔ _) ∧ (1 < T.rootMultiplicity 0 ↔ _)
    rw [rootMultiplicity_pos hT, one_lt_rootMultiplicity_iff_isRoot hT]
    change (T.eval 0 = 0 ↔ _) ∧ (T.eval 0 = 0 ∧ T.derivative.eval 0 = 0 ↔ _)
    rw [hf]
    refine ⟨Iff.rfl, and_congr_right fun hfix => ?_⟩
    have hq : Q.eval 0 = 0 := by
      simpa [hre] using hf.mpr hfix
    have hp : P.eval 0 ≠ 0 := by
      have h := M.property 1 0 ((pair_ne_zero_iff 1 0).2 (Or.inl one_ne_zero))
      rw [← eval_reflectedForm, ← eval_reflectedForm] at h
      exact h.resolve_right (not_not_intro hq)
    have hlocal : (fun z => D12Complex.infinityChart
        (RatdefsSpec.evalHomogeneousPair M (infinityParametrization z))) =ᶠ[𝓝 (0 : ℂ)] fun z => Q.eval z / P.eval z := by
      filter_upwards [P.continuous.continuousAt.eventually_ne hp] with z hz
      rw [evaluate_pair_reciprocal]
      exact reciprocal_output _ _ hz
    change _ ↔ fixedPointMultiplier (RatdefsSpec.evalHomogeneousPair M) sphereInfty = 1
    unfold fixedPointMultiplier ClDivisorSpec.fixedPointMultiplier
    rw [degreeCoordinate_infty]
    change _ ↔ deriv (fun z => D12Complex.infinityChart
      (RatdefsSpec.evalHomogeneousPair M (infinityParametrization z))) 0 = 1
    have hneg : T = -(Q - X * P) := by rw [hre]; ring
    rw [hlocal.deriv_eq, hneg, derivative_neg, eval_neg, neg_eq_zero]
    exact root_deriv_quotient Q P 0 hp (by simpa using hq)

private theorem reflect_constant_linear {n : ℕ} (P : BinaryForm (n + 2)) :
    ((dehomogenize P).reflect (n + 2)).eval 0 = P (Fin.last (n + 2)) ∧
    ((dehomogenize P).reflect (n + 2)).derivative.eval 0 =
      P (Fin.last (n + 1)).castSucc := by
  constructor
  · rw [← coeff_zero_eq_eval_zero, coeff_reflect, revAt_le (Nat.zero_le _), Nat.sub_zero]
    exact coeff_dehomogenize P (Fin.last (n + 2))
  · rw [← coeff_zero_eq_eval_zero, coeff_derivative, coeff_reflect, revAt_le (by omega : 1 ≤ n + 2)]
    simp only [Nat.cast_zero, zero_add, mul_one]
    exact coeff_dehomogenize_at P (by omega)

theorem projectiveDiscriminant_roots : ClDivisorSpec.projectiveDiscriminant_roots_type := by
  intro m hm P hP
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  have hc : ClDivisorSpec.projectiveDiscriminant hm P = ClResultantSpec.binaryDiscriminant P := by
    rfl
  rw [hc, binaryDiscriminant_eq_zero_iff P hP]
  change ClResultantSpec.HasMultipleProjectiveRoot P ↔ _
  rw [ClResultantSpec.HasMultipleProjectiveRoot]
  have hfinite (z : ℂ) : 1 < binaryRootMultiplicity P (sphereFinite z) ↔ _ :=
    one_lt_rootMultiplicity_iff_isRoot (dehom_ne_zero hP)
  have hinfty : 1 < binaryRootMultiplicity P sphereInfty ↔
      P (Fin.last (n + 2)) = 0 ∧ P (Fin.last (n + 1)).castSucc = 0 := by
    change 1 < ((dehomogenize P).reflect _).rootMultiplicity 0 ↔ _
    rw [one_lt_rootMultiplicity_iff_isRoot (reflect_dehom_ne_zero hP)]
    change ((dehomogenize P).reflect (n + 2)).eval 0 = 0 ∧
      ((dehomogenize P).reflect (n + 2)).derivative.eval 0 = 0 ↔ _
    rw [(reflect_constant_linear P).1, (reflect_constant_linear P).2]
  constructor
  · rintro (⟨z, hz⟩ | hi)
    · exact ⟨sphereFinite z, (hfinite z).mpr hz⟩
    · exact ⟨sphereInfty, hinfty.mpr hi⟩
  · rintro ⟨p, hp⟩
    induction p using OnePoint.rec with
    | infty => exact Or.inr (hinfty.mp hp)
    | coe z => exact Or.inl ⟨z, (hfinite z).mp hp⟩

theorem criticalDiscriminant_simple : ClDivisorSpec.criticalDiscriminant_simple_type := by
  intro d hd M
  rw [ne_eq, projectiveDiscriminant_roots _ _ (binaryJacobian_ne_zero hd M)]
  simp only [not_exists, binaryJacobian_divisor hd M]
  constructor
  · intro h p hp
    change _ ∧ 1 < DegreeDefsSpec.localDegree (RatdefsSpec.evalHomogeneousPair M) p at hp
    have hb := h p
    omega
  · intro h p hp
    have hb := h p ⟨Set.mem_univ p, by omega⟩
    omega

private theorem degree_iterate_lower {d n : ℕ} (hd : 2 ≤ d) (hn : 1 ≤ n) : 2 ≤ d ^ n := by
  cases n with
  | zero => omega
  | succ n =>
    rw [pow_succ']
    have h := Nat.one_le_pow n d (by omega)
    simpa using Nat.mul_le_mul hd h

theorem fixedPointDiscriminant_multiplier : ClDivisorSpec.fixedPointDiscriminant_multiplier_type := by
  intro d n hd hn M
  obtain ⟨ha, he⟩ := homogeneousIterate_represents M n
  let K : AdmissiblePair (d ^ n) := ⟨ClDivisorSpec.homogeneousIterate M.val n, ha⟩
  change ClDivisorSpec.projectiveDiscriminant _ (ClDivisorSpec.fixedPointForm K.val) = 0 ↔ _
  rw [projectiveDiscriminant_roots _ _ (fixedPointForm_ne_zero (degree_iterate_lower hd hn) K)]
  simp_rw [(fixedPointForm_divisor (degree_iterate_lower hd hn) K _).2]
  change RatdefsSpec.evalHomogeneousPair K = _ at he
  rw [he]

private theorem eval_powerMapPair (d : ℕ) (x y : ℂ) :
    RatdefsSpec.evalBinaryForm (ClDivisorSpec.powerMapPair d).1 x y = x ^ d ∧
      RatdefsSpec.evalBinaryForm (ClDivisorSpec.powerMapPair d).2 x y = y ^ d := by
  change RatdefsSpec.evalBinaryForm (homogenize d (X ^ d)) x y = _ ∧ RatdefsSpec.evalBinaryForm (homogenize d 1) x y = _
  rw [← monomial_one_right_eq_X_pow, ← monomial_zero_one,
    eval_homogenize_monomial (Nat.le_refl d), eval_homogenize_monomial (Nat.zero_le d)]
  simp

theorem powerMapPair_admissible : ClDivisorSpec.powerMapPair_admissible_type := by
  intro d _ x y h
  rw [(eval_powerMapPair d x y).1, (eval_powerMapPair d x y).2]
  rcases (pair_ne_zero_iff x y).1 h with hx | hy
  · exact Or.inl (pow_ne_zero _ hx)
  · exact Or.inr (pow_ne_zero _ hy)

private theorem powerMap_iterate_finite {d : ℕ} (h : RatdefsSpec.IsAdmissible (ClDivisorSpec.powerMapPair d))
    (n : ℕ) (z : ℂ) :
    (RatdefsSpec.evalHomogeneousPair ⟨ClDivisorSpec.powerMapPair d, h⟩)^[n] (sphereFinite z) = sphereFinite (z ^ d ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ', Function.comp_apply, ih, ← finite_input,
      evalHomogeneousPair_projectivePoint _ _ _ ((pair_ne_zero_iff _ _).2 (Or.inr one_ne_zero)),
      (eval_powerMapPair d _ _).1, (eval_powerMapPair d _ _).2, one_pow, finite_input,
      pow_succ, pow_mul]

private theorem powerMap_iterate_reciprocal {d : ℕ} (h : RatdefsSpec.IsAdmissible (ClDivisorSpec.powerMapPair d))
    (n : ℕ) (w : ℂ) :
    (RatdefsSpec.evalHomogeneousPair ⟨ClDivisorSpec.powerMapPair d, h⟩)^[n] (infinityParametrization w) =
      infinityParametrization (w ^ d ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ', Function.comp_apply, ih, ← reciprocal_input,
      evalHomogeneousPair_projectivePoint _ _ _ ((pair_ne_zero_iff _ _).2 (Or.inl one_ne_zero)),
      (eval_powerMapPair d _ _).1, (eval_powerMapPair d _ _).2, one_pow, reciprocal_input,
      pow_succ, pow_mul]

theorem powerMap_iterate_multipliers : ClDivisorSpec.powerMap_iterate_multipliers_type := by
  classical
  intro d n hd hn h p g hfix
  have hl := degree_iterate_lower hd hn
  induction p using OnePoint.rec with
  | infty =>
    change fixedPointMultiplier g sphereInfty = _
    have he : (fun w => D12Complex.infinityChart (g (infinityParametrization w))) =
        fun w => w ^ d ^ n := by
      funext w
      dsimp [g]
      rw [powerMap_iterate_reciprocal h, ← reciprocal_input]
      simpa using reciprocal_output 1 (w ^ d ^ n) one_ne_zero
    unfold fixedPointMultiplier ClDivisorSpec.fixedPointMultiplier
    rw [degreeCoordinate_infty]
    change deriv (fun w => D12Complex.infinityChart (g (infinityParametrization w))) 0 = _
    rw [he, show deriv (fun w : ℂ => w ^ d ^ n) _ = _ from ((hasDerivAt_id _).pow (d ^ n)).deriv]
    simp [zero_pow (show d ^ n - 1 ≠ 0 by omega), sphereInfty, DiskSpec.sphereInfty]
  | coe z =>
    change fixedPointMultiplier g (sphereFinite z) = _
    have hpow : z ^ d ^ n = z := OnePoint.coe_injective
      ((powerMap_iterate_finite h n z).symm.trans hfix)
    have he : (fun w => D12Complex.finiteChart (g (sphereFinite w))) =
        fun w => w ^ d ^ n := by
      funext w
      dsimp [g]
      rw [powerMap_iterate_finite h]
      rfl
    unfold fixedPointMultiplier ClDivisorSpec.fixedPointMultiplier
    rw [degreeCoordinate_finite]
    change deriv (fun w => D12Complex.finiteChart (g (sphereFinite w))) z = _
    rw [he, show deriv (fun w : ℂ => w ^ d ^ n) _ = _ from ((hasDerivAt_id _).pow (d ^ n)).deriv]
    by_cases hz : z = 0
    · subst z
      simp [zero_pow (show d ^ n - 1 ≠ 0 by omega), sphereFinite, DiskSpec.sphereFinite]
    · have hu : z ^ (d ^ n - 1) = 1 := by
        apply mul_right_cancel₀ hz
        rw [← pow_succ, Nat.sub_add_cancel (by omega), one_mul, hpow]
      simp [hu, hz, sphereFinite, DiskSpec.sphereFinite, D12Complex.sphereFinite,
        DiskSpec.sphereInfty, D12Complex.sphereInfty]

theorem fixedPointDiscriminant_proper : ClDivisorSpec.fixedPointDiscriminant_proper_type := by
  classical
  intro d n hd hn h hz
  let M : AdmissiblePair d := ⟨ClDivisorSpec.powerMapPair d, h⟩
  obtain ⟨p, hp, hm⟩ := (fixedPointDiscriminant_multiplier hd hn M).mp hz
  have hmul := powerMap_iterate_multipliers hd hn h p hp
  rw [hm] at hmul
  split at hmul
  · simp at hmul
  · have h := degree_iterate_lower hd hn
    have he : 1 = d ^ n := by exact_mod_cast hmul
    omega

section PolynomialDependence

open scoped BigOperators

private def CoefficientFamily {d : ℕ} (k : ℕ) (f : HomogeneousPair d → ℂ) : Prop :=
  ∃ F : MvPolynomial (ClParamdefsSpec.CoefficientIndex d) ℂ, F.IsHomogeneous k ∧
    ∀ M, MvPolynomial.eval (ClParamdefsSpec.pairCoefficients d M) F = f M

private def PolynomialFamily {d : ℕ} (k : ℕ) (P : HomogeneousPair d → ℂ[X]) : Prop :=
  ∀ i, CoefficientFamily k (fun M => (P M).coeff i)

private theorem family_const {d : ℕ} (c : ℂ) : CoefficientFamily (d := d) 0 (fun _ => c) :=
  ⟨MvPolynomial.C c, MvPolynomial.isHomogeneous_C _ _, fun _ => MvPolynomial.eval_C _⟩

private theorem family_sub {d k : ℕ} {f g : HomogeneousPair d → ℂ}
    (hf : CoefficientFamily k f) (hg : CoefficientFamily k g) :
    CoefficientFamily k (fun M => f M - g M) := by
  obtain ⟨F, hF, eF⟩ := hf
  obtain ⟨G, hG, eG⟩ := hg
  exact ⟨F - G, hF.sub hG, fun M => by rw [map_sub, eF, eG]⟩

private theorem family_mul {d k l : ℕ} {f g : HomogeneousPair d → ℂ}
    (hf : CoefficientFamily k f) (hg : CoefficientFamily l g) :
    CoefficientFamily (k + l) (fun M => f M * g M) := by
  obtain ⟨F, hF, eF⟩ := hf
  obtain ⟨G, hG, eG⟩ := hg
  exact ⟨F * G, hF.mul hG, fun M => by rw [map_mul, eF, eG]⟩

private theorem family_sum {d k : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → HomogeneousPair d → ℂ)
    (h : ∀ i ∈ s, CoefficientFamily k (f i)) :
    CoefficientFamily k (fun M => ∑ i ∈ s, f i M) := by
  classical
  have hall : ∀ i, ∃ F : MvPolynomial (ClParamdefsSpec.CoefficientIndex d) ℂ,
      F.IsHomogeneous k ∧ ∀ M, i ∈ s →
        MvPolynomial.eval (ClParamdefsSpec.pairCoefficients d M) F = f i M := by
    intro i
    by_cases hi : i ∈ s
    · obtain ⟨F, hF, eF⟩ := h i hi
      exact ⟨F, hF, fun M _ => eF M⟩
    · exact ⟨0, MvPolynomial.isHomogeneous_zero _ _ _, fun _ hh => (hi hh).elim⟩
  choose F hF eF using hall
  refine ⟨∑ i ∈ s, F i, MvPolynomial.IsHomogeneous.sum _ _ _ (fun i _ => hF i), fun M => ?_⟩
  rw [map_sum]
  exact Finset.sum_congr rfl (fun i hi => eF i M hi)

private theorem polyFamily_const {d : ℕ} (P : ℂ[X]) :
    PolynomialFamily (d := d) 0 (fun _ => P) := fun i => family_const (P.coeff i)

private theorem polyFamily_mul {d k l : ℕ} {P Q : HomogeneousPair d → ℂ[X]}
    (hP : PolynomialFamily k P) (hQ : PolynomialFamily l Q) :
    PolynomialFamily (k + l) (fun M => P M * Q M) := by
  intro i
  simp only [coeff_mul]
  exact family_sum _ _ (fun j _ => family_mul (hP j.1) (hQ j.2))

private theorem polyFamily_sub {d k : ℕ} {P Q : HomogeneousPair d → ℂ[X]}
    (hP : PolynomialFamily k P) (hQ : PolynomialFamily k Q) :
    PolynomialFamily k (fun M => P M - Q M) := by
  intro i
  simp only [coeff_sub]
  exact family_sub (hP i) (hQ i)

private theorem polyFamily_sum {d k : ℕ} {ι : Type*} (s : Finset ι)
    (P : ι → HomogeneousPair d → ℂ[X])
    (hP : ∀ j ∈ s, PolynomialFamily k (P j)) :
    PolynomialFamily k (fun M => ∑ j ∈ s, P j M) := by
  intro i
  simp only [finsetSum_coeff]
  exact family_sum _ _ (fun j hj => hP j hj i)

private theorem polyFamily_pow {d k : ℕ} {P : HomogeneousPair d → ℂ[X]}
    (hP : PolynomialFamily k P) (e : ℕ) :
    PolynomialFamily (k * e) (fun M => P M ^ e) := by
  induction e with
  | zero => simpa only [Nat.mul_zero, pow_zero] using (polyFamily_const (d := d) 1)
  | succ e ih =>
    simpa only [Nat.mul_succ, pow_succ] using polyFamily_mul ih hP

private theorem polyFamily_derivative {d k : ℕ} {P : HomogeneousPair d → ℂ[X]}
    (hP : PolynomialFamily k P) : PolynomialFamily k (fun M => (P M).derivative) := by
  intro i
  simp only [coeff_derivative]
  simpa only [Nat.add_zero] using family_mul (hP (i + 1)) (family_const ((i : ℂ) + 1))

private def FormFamily {d e : ℕ} (k : ℕ) (A : HomogeneousPair d → BinaryForm e) : Prop :=
  ∀ i, CoefficientFamily k (fun M => A M i)

private theorem formFamily_monomial {d k : ℕ} (i : ℕ) {f : HomogeneousPair d → ℂ}
    (h : CoefficientFamily k f) : PolynomialFamily k (fun M => monomial i (f M)) := by
  intro j
  by_cases hij : i = j
  · simpa [coeff_monomial, hij] using h
  · exact ⟨0, MvPolynomial.isHomogeneous_zero _ _ _, by simp [coeff_monomial, hij]⟩

private theorem formFamily_dehomogenize {d k e : ℕ} {A : HomogeneousPair d → BinaryForm e}
    (hA : FormFamily k A) : PolynomialFamily k (fun M => dehomogenize (A M)) := by
  exact polyFamily_sum (Finset.univ : Finset (Fin (e + 1)))
    (fun i M => monomial i (A M i)) (fun i _ => formFamily_monomial i (hA i))

private theorem polyFamily_homogenize {d k : ℕ} {P : HomogeneousPair d → ℂ[X]}
    (hP : PolynomialFamily k P) (e : ℕ) :
    FormFamily k (fun M => homogenize e (P M)) := fun i => hP i

private theorem coordinateFamily (d : ℕ) :
    FormFamily 1 (fun M : HomogeneousPair d => M.1) ∧
    FormFamily 1 (fun M : HomogeneousPair d => M.2) := by
  let e : Fin (d + 1) ⊕ Fin (d + 1) ≃ ClParamdefsSpec.CoefficientIndex d :=
    finSumFinEquiv.trans (finCongr (by omega))
  have h (i : Fin (d + 1) ⊕ Fin (d + 1)) :
      CoefficientFamily 1 (fun M : HomogeneousPair d => Sum.elim M.1 M.2 i) := by
    refine ⟨MvPolynomial.X (e i), MvPolynomial.isHomogeneous_X _ _, fun M => ?_⟩
    rw [MvPolynomial.eval_X]
    change (Sum.elim M.1 M.2) (e.symm (e i)) = _
    rw [e.symm_apply_apply]
  exact ⟨fun i => h (.inl i), fun i => h (.inr i)⟩

theorem criticalDivisor_polynomial : ClDivisorSpec.criticalDivisor_polynomial_type := by
  intro d hd
  obtain ⟨hA, hB⟩ := coordinateFamily d
  have hP := formFamily_dehomogenize hA
  have hQ := formFamily_dehomogenize hB
  have hW := polyFamily_sub (polyFamily_mul (polyFamily_derivative hP) hQ)
    (polyFamily_mul hP (polyFamily_derivative hQ))
  exact polyFamily_homogenize (polyFamily_mul (polyFamily_const (C (d : ℂ))) hW) (2 * d - 2)

private theorem substituteFamily {d e k : ℕ} {A : HomogeneousPair d → BinaryForm d}
    {B : HomogeneousPair d → HomogeneousPair e}
    (hA : FormFamily 1 A) (hB₁ : FormFamily k (fun M => (B M).1))
    (hB₂ : FormFamily k (fun M => (B M).2)) :
    FormFamily (1 + k * d) (fun M => HomogeneousSpec.substituteBinaryForm (A M) (B M)) := by
  apply polyFamily_homogenize
  apply polyFamily_sum
  intro i _
  have hp := polyFamily_pow (formFamily_dehomogenize hB₁) (i : ℕ)
  have hq := polyFamily_pow (formFamily_dehomogenize hB₂) (d - (i : ℕ))
  have hc : PolynomialFamily 1 (fun M => C (A M i)) := formFamily_monomial 0 (hA i)
  have he : k * (i : ℕ) + k * (d - (i : ℕ)) = k * d := by
    rw [← Nat.mul_add, Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt)]
  change PolynomialFamily (1 + k * d) (fun M => C (A M i) *
    (dehomogenize (B M).1 ^ (i : ℕ) * dehomogenize (B M).2 ^ (d - (i : ℕ))))
  simpa only [he] using polyFamily_mul hc (polyFamily_mul hp hq)

private theorem iterateFamily_cast {d a b k : ℕ} (h : a = b)
    (P : HomogeneousPair d → HomogeneousPair a)
    (h₁ : FormFamily k (fun M => (P M).1)) (h₂ : FormFamily k (fun M => (P M).2)) :
    FormFamily k (fun M => (h ▸ P M : HomogeneousPair b).1) ∧
      FormFamily k (fun M => (h ▸ P M : HomogeneousPair b).2) := by
  subst b
  exact ⟨h₁, h₂⟩

private theorem iterateFamily (d n : ℕ) :
    FormFamily (∑ i ∈ Finset.range n, d ^ i) (fun M : HomogeneousPair d =>
        (ClDivisorSpec.homogeneousIterate M n).1) ∧
    FormFamily (∑ i ∈ Finset.range n, d ^ i) (fun M : HomogeneousPair d =>
        (ClDivisorSpec.homogeneousIterate M n).2) := by
  induction n with
  | zero =>
    exact ⟨polyFamily_homogenize (polyFamily_const X) 1,
      polyFamily_homogenize (polyFamily_const 1) 1⟩
  | succ n ih =>
    obtain ⟨hA, hB⟩ := coordinateFamily d
    have e : ∑ i ∈ Finset.range (n + 1), d ^ i = 1 + (∑ i ∈ Finset.range n, d ^ i) * d := by
      rw [Finset.sum_range_succ', Finset.sum_mul]
      simp [pow_succ, Nat.add_comm]
    rw [e]
    exact iterateFamily_cast (pow_succ' d n).symm _
      (substituteFamily hA ih.1 ih.2) (substituteFamily hB ih.1 ih.2)

theorem fixedPointDivisor_polynomial : ClDivisorSpec.fixedPointDivisor_polynomial_type := by
  intro d n
  obtain ⟨hA, hB⟩ := iterateFamily d n
  have hX := polyFamily_mul (polyFamily_const X) (formFamily_dehomogenize hB)
  rw [Nat.zero_add] at hX
  exact polyFamily_homogenize (polyFamily_sub (formFamily_dehomogenize hA) hX) (d ^ n + 1)

private theorem discriminantFamily {d e k : ℕ} (he : 2 ≤ e)
    {A : HomogeneousPair d → BinaryForm e} (hA : FormFamily k A) :
    ∃ m, CoefficientFamily m (fun M => ClDivisorSpec.projectiveDiscriminant he (A M)) := by
  classical
  obtain ⟨j, rfl⟩ : ∃ j, e = j + 2 := ⟨e - 2, by omega⟩
  obtain ⟨F, hF, eF⟩ := binaryDiscriminant_polynomial j
  choose G hG eG using hA
  refine ⟨k * ((j + 1) + (j + 1)), MvPolynomial.eval₂ MvPolynomial.C G F,
    hF.eval₂ _ _ (MvPolynomial.isHomogeneous_C _) hG, fun M => ?_⟩
  rw [MvPolynomial.eval₂_comp_left]
  have hcomp : (MvPolynomial.eval (ClParamdefsSpec.pairCoefficients d M)).comp
      MvPolynomial.C = RingHom.id ℂ := by
    ext c
    exact MvPolynomial.eval_C c
  rw [hcomp, show (MvPolynomial.eval (ClParamdefsSpec.pairCoefficients d M)) ∘ G = A M
    from funext (fun i => eG i M)]
  exact eF (A M)

theorem criticalDiscriminant_polynomial : ClDivisorSpec.criticalDiscriminant_polynomial_type := by
  intro d hd
  obtain ⟨m, F, hF, eF⟩ := discriminantFamily (by omega : 2 ≤ 2 * d - 2)
    (criticalDivisor_polynomial hd)
  exact ⟨F, ⟨m, hF⟩, eF⟩

theorem fixedPointDiscriminant_polynomial : ClDivisorSpec.fixedPointDiscriminant_polynomial_type := by
  intro d hd n hn
  obtain ⟨m, F, hF, eF⟩ := discriminantFamily
    (by have := degree_iterate_lower hd hn; omega : 2 ≤ d ^ n + 1)
    (fixedPointDivisor_polynomial n)
  exact ⟨F, ⟨m, hF⟩, eF⟩

end PolynomialDependence

end YeChenII
