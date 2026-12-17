import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.TopCoordinates
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.BinomialPhases
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

open scoped BigOperators

namespace ComplexShiftLimits

noncomputable section

theorem signedBinomialFactorial (h : ℤ) (j : ℕ) :
    (j.factorial : ℤ) * signedBinomial h j = (descPochhammer ℤ j).eval h := by
  simpa only [signedBinomial, TopCoordinatesSpec.signedBinomial, nsmul_eq_mul,
    ← Polynomial.eval_eq_smeval] using (Ring.descPochhammer_eq_factorial_smul_choose h j).symm

theorem signedBinomialAdd (h s : ℤ) (j : ℕ) :
    signedBinomial (h + s) j =
      ∑ ij ∈ Finset.antidiagonal j, signedBinomial h ij.1 * signedBinomial s ij.2 :=
  Ring.add_choose_eq j (Commute.all h s)

theorem signedBinomialSucc (h : ℤ) (j : ℕ) :
    signedBinomial (h + 1) (j + 1) = signedBinomial h (j + 1) + signedBinomial h j :=
  (Ring.choose_succ_succ h j).trans (add_comm _ _)

private theorem int_path_eq_of_succ {G : Type*} {P Q : ℤ → G}
    (h0 : P 0 = Q 0) (hs : ∀ x, P (x + 1) = Q (x + 1) ↔ P x = Q x) :
    P = Q := by
  funext x
  induction x using Int.induction_on with
  | zero => exact h0
  | succ i ih => exact (hs i).mpr ih
  | pred i ih => exact (hs ((-↑i : ℤ) - 1)).mp (by simpa using ih)

section Group
variable {G : Type*} [CommGroup G]

private def diff (s : ℤ) (P : ℤ → G) : ℤ → G := fun x => P (x + s) / P x

private theorem path_eq_of_diff_eq {P Q : ℤ → G} (h0 : P 0 = Q 0)
    (hd : diff 1 P = diff 1 Q) : P = Q := by
  apply int_path_eq_of_succ h0
  intro x
  have e := congrFun hd x
  change P (x + 1) / P x = Q (x + 1) / Q x at e
  constructor
  · intro h
    rw [h] at e
    simpa only [div_eq_mul_inv, mul_left_cancel_iff, inv_inj] using e
  · intro h
    rw [h] at e
    exact div_left_injective e

private theorem diff_const (s : ℤ) (c : G) : diff s (fun _ => c) = 1 := by
  ext x
  simp [diff]

private theorem path_eq_const {P : ℤ → G} (h : diff 1 P = 1) : P = fun _ => P 0 :=
  path_eq_of_diff_eq rfl (h.trans (diff_const 1 (P 0)).symm)

private def binomialPath {k : ℕ} (A : Fin (k + 1) → G) : ℤ → G :=
  fun x => ∏ j : Fin (k + 1), A j ^ signedBinomial x j.val

private theorem binomialPath_at_zero {k : ℕ} (A : Fin (k + 1) → G) :
    binomialPath A 0 = A 0 := by
  rw [binomialPath, Fin.prod_univ_succ]
  simp [signedBinomial, TopCoordinatesSpec.signedBinomial, Ring.choose_zero_succ]

private theorem diff_binomialPath {k : ℕ} (A : Fin (k + 2) → G) :
    diff 1 (binomialPath A) = binomialPath (A ∘ Fin.succ) := by
  funext x
  simp only [diff, binomialPath, ← Finset.prod_div_distrib]
  rw [Fin.prod_univ_succ]
  have hz : signedBinomial (x+1) 0 = 1 := Ring.choose_zero_right _
  have hz' : signedBinomial x 0 = 1 := Ring.choose_zero_right _
  simp only [Fin.val_zero, hz, hz', div_self', one_mul, Fin.val_succ,
    signedBinomialSucc, zpow_add, mul_div_cancel_left, Function.comp_apply]

private theorem binomialPath_properties (k : ℕ) (A : Fin (k + 1) → G) :
    (diff 1)^[k + 1] (binomialPath A) = 1 ∧
      ∀ j : Fin (k + 1), (diff 1)^[j.val] (binomialPath A) 0 = A j := by
  induction k with
  | zero =>
    have he : binomialPath A = fun _ => A 0 := by
      funext x
      simp [binomialPath, signedBinomial, TopCoordinatesSpec.signedBinomial]
    refine ⟨by simpa [he] using diff_const 1 (A 0), ?_⟩
    intro j
    fin_cases j
    exact binomialPath_at_zero A
  | succ k ih =>
    obtain ⟨hd, hj⟩ := ih (A ∘ Fin.succ)
    refine ⟨?_, ?_⟩
    · rwa [Function.iterate_succ_apply, diff_binomialPath]
    · intro j
      refine Fin.cases ?_ (fun i => ?_) j
      · exact binomialPath_at_zero A
      · simpa only [Fin.val_succ, Function.iterate_succ_apply, diff_binomialPath, Function.comp_apply] using hj i

private theorem binomialPath_exists (k : ℕ) (P : ℤ → G)
    (h : (diff 1)^[k + 1] P = 1) : ∃ A : Fin (k + 1) → G, P = binomialPath A := by
  induction k generalizing P with
  | zero =>
    refine ⟨fun _ => P 0, (path_eq_const h).trans ?_⟩
    funext x
    simp [binomialPath, signedBinomial, TopCoordinatesSpec.signedBinomial]
  | succ k ih =>
    obtain ⟨A, hA⟩ := ih (diff 1 P) (by simpa only [Function.iterate_succ_apply] using h)
    refine ⟨Fin.cons (P 0) A, path_eq_of_diff_eq ?_ ?_⟩
    · rw [binomialPath_at_zero, Fin.cons_zero]
    · rw [diff_binomialPath]
      exact hA

private theorem binomialPath_canonical (k : ℕ) (P : ℤ → G)
    (h : (diff 1)^[k + 1] P = 1) :
    P = binomialPath (fun j : Fin (k + 1) => (diff 1)^[j.val] P 0) := by
  obtain ⟨A, rfl⟩ := binomialPath_exists k P h
  have he := funext (binomialPath_properties k A).2
  rw [he]

end Group

theorem binomialPhaseCoordinates (k : ℕ) (A : Fin (k + 1) → Circle) :
    IsPhasePolynomial k (binomialPhase A) ∧
    ∀ j : Fin (k + 1), iteratedPhaseDifference j.val (binomialPhase A) 0 = A j :=
  binomialPath_properties k A

theorem phasePolynomialExpansion (k : ℕ) (P : Path Circle) : IsPhasePolynomial k P ↔
    ∃! A : Fin (k + 1) → Circle, P = binomialPhase A := by
  constructor
  · intro h
    obtain ⟨A, rfl⟩ := binomialPath_exists k P h
    refine ⟨A, rfl, fun B hB => ?_⟩
    funext j
    rw [← (binomialPhaseCoordinates k B).2 j, ← (binomialPhaseCoordinates k A).2 j, ← hB]
    rfl
  · rintro ⟨A, rfl, _⟩
    exact (binomialPhaseCoordinates k A).1

theorem phasePolynomialFiberIff (k : ℕ) (t : Circle) (P : Path Circle) :
    P ∈ phasePolynomialFiber k t ↔ IsPhasePolynomial k P ∧ leadingDifference k P = t := by
  constructor
  · rintro ⟨A, hA, rfl⟩
    exact ⟨(binomialPhaseCoordinates k A).1,
      ((binomialPhaseCoordinates k A).2 (Fin.last k)).trans hA⟩
  · rintro ⟨hP, ht⟩
    obtain ⟨A, rfl⟩ := binomialPath_exists k P hP
    exact ⟨A, ((binomialPhaseCoordinates k A).2 (Fin.last k)).symm.trans ht, rfl⟩

theorem binomialPhaseShift (k : ℕ) (A : Fin (k + 1) → Circle) :
    shift (binomialPhase A) = binomialPhase (fun j =>
      if hj : j.val < k then A j * A ⟨j.val + 1, Nat.succ_lt_succ hj⟩ else A j) := by
  cases k with
  | zero =>
    simp only [Nat.not_lt_zero, dite_false, binomialPhaseZero]
    rfl
  | succ k =>
    funext x
    change binomialPath A (x + 1) = binomialPath _ x
    calc
      _ = binomialPath A x * diff 1 (binomialPath A) x := by simp [diff]
      _ = _ := by
        rw [diff_binomialPath]
        simp only [binomialPath]
        rw [Fin.prod_univ_castSucc (f := fun j => A j ^ signedBinomial x j.val)]
        rw [Fin.prod_univ_castSucc (f := fun j =>
          (if hj : j.val < k + 1 then A j * A ⟨j.val + 1, Nat.succ_lt_succ hj⟩ else A j) ^
            signedBinomial x j.val)]
        simp only [Fin.val_last, lt_irrefl, dite_false, Fin.val_castSucc, Fin.is_lt, dite_true,
          mul_zpow, Function.comp_apply]
        rw [Finset.prod_mul_distrib, mul_right_comm]
        rfl

section Progression
variable {G : Type*} [CommGroup G]

private theorem diff_commute (s t : ℤ) : Function.Commute (diff s : (ℤ → G) → ℤ → G) (diff t) := by
  intro P
  funext x
  simp only [diff, add_right_comm x s t]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv, mul_assoc, mul_left_comm, mul_comm]

private theorem diff_progression (P : ℤ → G) (a s : ℤ) :
    diff 1 (fun n => P (a + n * s)) = fun n => diff s P (a + n * s) := by
  funext n
  simp only [diff, add_mul, one_mul, add_assoc]

private theorem iterate_diff_progression (k : ℕ) (P : ℤ → G) (a s : ℤ) :
    (diff 1)^[k] (fun n => P (a + n * s)) = fun n => (diff s)^[k] P (a + n * s) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply' (diff 1), ih, diff_progression]
    simp only [Function.iterate_succ_apply' (diff s)]

private theorem diff_of_const_diff {P : ℤ → G} {c : G}
    (h : diff 1 P = fun _ => c) (s : ℤ) : diff s P = fun _ => c ^ s := by
  funext x
  have hs (y : ℤ) : P (y + 1) = c * P y := div_eq_iff_eq_mul.mp (congrFun h y)
  have he : (fun n : ℤ => P (x + n)) = fun n => c ^ n * P x := by
    apply int_path_eq_of_succ (by simp)
    intro n
    rw [← add_assoc, hs, zpow_add, zpow_one, mul_comm (c ^ n) c, mul_assoc,
      mul_right_inj]
  change P (x + s) / P x = c ^ s
  rw [congrFun he s, mul_div_cancel_right]

private theorem progression_properties (k : ℕ) (P : ℤ → G) (a s : ℤ)
    (hP : (diff 1)^[k + 1] P = 1) :
    (diff 1)^[k + 1] (fun n => P (a + n * s)) = 1 ∧
    (diff 1)^[k] (fun n => P (a + n * s)) 0 = ((diff 1)^[k] P 0) ^ (s ^ k) := by
  induction k generalizing P with
  | zero =>
    have hc := path_eq_const hP
    refine ⟨?_, ?_⟩
    · have he : (fun n => P (a + n * s)) = fun _ => P 0 := by
        funext n
        exact congrFun hc (a + n * s)
      rw [he, Function.iterate_one]
      exact diff_const 1 _
    ·
      simp only [Function.iterate_zero_apply, pow_zero, zpow_one, zero_mul, add_zero]
      exact congrFun hc a
  | succ k ih =>
    have hc : diff 1 ((diff 1)^[k + 1] P) = 1 := by
      rwa [← Function.iterate_succ_apply' (diff 1) k.succ P]
    have ht : diff 1 ((diff 1)^[k] P) = fun _ => (diff 1)^[k + 1] P 0 := by
      rw [← Function.iterate_succ_apply' (diff 1) k P]
      exact path_eq_const hc
    have hd : (diff 1)^[k + 1] (diff s P) = 1 := by
      rw [← ((diff_commute s 1).iterate_right (k + 1)) P, path_eq_const hc]
      exact diff_const s _
    obtain ⟨hdeg, htop⟩ := ih (diff s P) hd
    simp only [Function.iterate_succ_apply (diff 1) (k + 1) (fun n => P (a + n * s)),
      Function.iterate_succ_apply (diff 1) k (fun n => P (a + n * s)), diff_progression]
    refine ⟨hdeg, htop.trans ?_⟩
    rw [← ((diff_commute s 1).iterate_right k) P, diff_of_const_diff ht,
      ← zpow_mul, pow_succ, mul_comm (s ^ k) s]

private theorem path_eq_of_initial (k : ℕ) (P Q : ℤ → G)
    (hP : (diff 1)^[k + 1] P = 1) (hQ : (diff 1)^[k + 1] Q = 1)
    (h : ∀ j : Fin (k + 1), P (j.val : ℤ) = Q (j.val : ℤ)) : P = Q := by
  induction k generalizing P Q with
  | zero =>
    rw [path_eq_const hP, path_eq_const hQ]
    exact congrArg (fun c : G => fun _ : ℤ => c) (h 0)
  | succ k ih =>
    apply path_eq_of_diff_eq (h 0)
    apply ih
    · rwa [← Function.iterate_succ_apply]
    · rwa [← Function.iterate_succ_apply]
    · intro j
      have h1 := h j.succ
      have h0 := h j.castSucc
      simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one] at h1
      simp only [Fin.val_castSucc] at h0
      simp only [diff, h1, h0]

end Progression

theorem phasePolynomialProgression (k : ℕ) (P : Path Circle) (a s : ℤ)
    (hP : IsPhasePolynomial k P) :
    IsPhasePolynomial k (fun n => P (a + n * s)) ∧
    leadingDifference k (fun n => P (a + n * s)) = leadingDifference k P ^ (s ^ k) :=
  progression_properties k P a s hP

theorem phasePolynomialStepDifference (k : ℕ) (P : Path Circle) (s h : ℤ)
    (hP : IsPhasePolynomial k P) :
    (phaseDifference s)^[k] P h = leadingDifference k P ^ (s ^ k) := by
  have he := congrFun (iterate_diff_progression k P h s) 0
  change leadingDifference k (fun n => P (h + n * s)) =
    (phaseDifference s)^[k] P (h + 0 * s) at he
  rw [zero_mul, add_zero] at he
  exact he.symm.trans (phasePolynomialProgression k P h s hP).2

theorem phasePolynomialProgressionConstant (k : ℕ) (P : Path Circle) (a s : ℤ) (c : Circle)
    (hP : IsPhasePolynomial k P) (h : ∀ j : Fin (k + 1), P (a + (j.val : ℤ) * s) = c) :
    ∀ n : ℤ, P (a + n * s) = c := by
  have hdeg : (diff 1)^[k + 1] (fun _ : ℤ => c) = 1 := by
    rw [Function.iterate_succ_apply, diff_const]
    exact Function.iterate_fixed (diff_const 1 (1 : Circle)) k
  exact congrFun (path_eq_of_initial k _ _ (phasePolynomialProgression k P a s hP).1 hdeg h)

open Polynomial

private theorem real_iterate_at_int (j : ℕ) (f : ℝ → ℝ) :
    (diff 1)^[j] (fun h : ℤ => Multiplicative.ofAdd (f (h : ℝ))) =
      fun h : ℤ => Multiplicative.ofAdd ((fwdDiff (1 : ℝ))^[j] f (h : ℝ)) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    funext h
    simp only [diff, Int.cast_add, Int.cast_one, fwdDiff]
    rfl

theorem realPolynomialBinomialExpansion (k : ℕ) (p : ℝ[X]) (hp : p.natDegree ≤ k)
    (h : ℤ) : p.eval (h : ℝ) =
      ∑ j : Fin (k + 1), ((fwdDiff (1 : ℝ))^[j.val] p.eval 0) * (signedBinomial h j.val : ℝ) := by
  let P : ℤ → Multiplicative ℝ := fun x => Multiplicative.ofAdd (p.eval (x : ℝ))
  have hd : (diff 1)^[k + 1] P = 1 := by
    dsimp only [P]
    rw [real_iterate_at_int (k + 1) p.eval, p.fwdDiff_iter_eq_zero_of_degree_lt (Nat.lt_succ_of_le hp)]
    rfl
  have he := congrArg (fun Q : ℤ → Multiplicative ℝ => (Q h).toAdd) (binomialPath_canonical k P hd)
  dsimp only [P] at he
  simp only [binomialPath, toAdd_prod, toAdd_zpow, real_iterate_at_int _ p.eval,
    Int.cast_zero, zsmul_eq_mul] at he
  calc
    _ = ∑ j : Fin (k + 1), (signedBinomial h j.val : ℝ) * ((fwdDiff (1 : ℝ))^[j.val] p.eval 0) := he
    _ = _ := Finset.sum_congr rfl fun _ _ => mul_comm _ _

private theorem real_top_difference (k : ℕ) (p : ℝ[X]) (hp : p.natDegree ≤ k) :
    (fwdDiff (1 : ℝ))^[k] p.eval 0 = (k.factorial : ℝ) * p.coeff k := by
  rcases lt_or_eq_of_le hp with h | rfl
  · rw [p.fwdDiff_iter_eq_zero_of_degree_lt h, coeff_eq_zero_of_natDegree_lt h, mul_zero]
    rfl
  · rw [p.fwdDiff_iter_degree_eq_factorial, leadingCoeff, Pi.smul_apply, smul_eq_mul, mul_comm]
    rfl

theorem realPolynomialPhase (k : ℕ) (p : ℝ[X]) (hp : p.natDegree ≤ k) :
    (fun h : ℤ => Circle.exp (p.eval (h : ℝ))) =
      binomialPhase (fun j : Fin (k + 1) => Circle.exp ((fwdDiff (1 : ℝ))^[j.val] p.eval 0)) ∧
    IsPhasePolynomial k (fun h : ℤ => Circle.exp (p.eval (h : ℝ))) ∧
    leadingDifference k (fun h : ℤ => Circle.exp (p.eval (h : ℝ))) =
      Circle.exp ((k.factorial : ℝ) * p.coeff k) := by
  let A : Fin (k + 1) → Circle := fun j => Circle.exp ((fwdDiff (1 : ℝ))^[j.val] p.eval 0)
  have he : (fun h : ℤ => Circle.exp (p.eval (h : ℝ))) = binomialPhase A := by
    funext h
    rw [realPolynomialBinomialExpansion k p hp h]
    change Circle.exp (∑ j : Fin (k + 1), _) = ∏ j : Fin (k + 1), A j ^ signedBinomial h j.val
    rw [show (fun j : Fin (k + 1) => ((fwdDiff (1 : ℝ))^[j.val] p.eval 0) *
        (signedBinomial h j.val : ℝ)) =
        fun j => (signedBinomial h j.val : ℝ) * ((fwdDiff (1 : ℝ))^[j.val] p.eval 0) from
          funext fun _ => mul_comm _ _]
    exact (map_sum Circle.expHom _ _).trans (Finset.prod_congr rfl fun _ _ => Circle.exp_intCast_mul _ _)
  refine ⟨he, he.symm ▸ (binomialPhaseCoordinates k A).1, ?_⟩
  rw [he]
  change iteratedPhaseDifference k (binomialPhase A) 0 = _
  have hc : iteratedPhaseDifference k (binomialPhase A) 0 = A (Fin.last k) :=
    (binomialPhaseCoordinates k A).2 (Fin.last k)
  rw [hc]
  exact congrArg Circle.exp (real_top_difference k p hp)

theorem phasePolynomialRealAngle (k : ℕ) (P : Path Circle) (hP : IsPhasePolynomial k P) :
    ∃ p : ℝ[X], p.natDegree ≤ k ∧ P = fun h : ℤ => Circle.exp (p.eval (h : ℝ)) := by
  obtain ⟨A, hA⟩ := binomialPath_exists k P hP
  choose θ hθ using fun j => Circle.exp_surjective (A j)
  let p : ℝ[X] := ∑ j : Fin (k + 1), C (θ j / (j.val.factorial : ℝ)) * descPochhammer ℝ j.val
  refine ⟨p, ?_, ?_⟩
  · apply natDegree_sum_le_of_forall_le
    intro j _
    exact (natDegree_C_mul_le _ _).trans ((descPochhammer_natDegree ℝ _).trans_le (Nat.le_of_lt_succ j.isLt))
  · rw [hA]
    funext h
    have hterm (j : Fin (k + 1)) : (θ j / (j.val.factorial : ℝ)) *
        (descPochhammer ℝ j.val).eval (h : ℝ) = (signedBinomial h j.val : ℝ) * θ j := by
      have hc := congrArg (fun z : ℤ => (z : ℝ)) (signedBinomialFactorial h j.val)
      push_cast at hc
      rw [← hc]
      have hn : (j.val.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j.val
      field_simp
    simp only [p, eval_finsetSum, eval_mul, eval_C, hterm, binomialPath]
    symm
    exact (map_sum Circle.expHom _ _).trans
      (Finset.prod_congr rfl fun j _ => (Circle.exp_intCast_mul _ _).trans (by rw [hθ j]))

end
end ComplexShiftLimits
