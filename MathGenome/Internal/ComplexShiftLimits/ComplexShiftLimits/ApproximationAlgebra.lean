import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Approximation
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PrimitiveParts
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ApproximationAlgebra
import MathGenome.Internal.ShiftLimits.ShiftLimits.Arithmetic.PowerSubgroup
import MathGenome.Internal.ShiftLimits.ShiftLimits.Arithmetic.RotationTail
import Batteries.Tactic.OpenPrivate

open Filter Finset
open scoped BigOperators Topology

namespace ComplexShiftLimits.ApproximationAlgebra

open ApproximationAlgebraSpec
open ShiftLimits.Phase hiding twist delta characterStar
open private delta_le_of_agree_above finite_characters trivialCharacter trivialCharacter_star twist_zero
  from MathGenome.Internal.ShiftLimits.ShiftLimits.Arithmetic.PowerSubgroup
open private angle_sq_le from MathGenome.Internal.ShiftLimits.ShiftLimits.Arithmetic.RotationTail

noncomputable section

private def eval (p : ℕ) : Phase →* Circle :=
  { toFun := fun f => f p, map_one' := rfl, map_mul' := fun _ _ => rfl }

private theorem twist_sum {ι : Type} [Fintype ι] (t : ι → ℝ) (m : ι → ℤ) :
    twist (∑ i, (m i : ℝ) * t i) = ∏ i, twist (t i) ^ m i := by
  apply ShiftLimits.Phase.ext
  intro n
  change Circle.exp ((∑ i, (m i : ℝ) * t i) * Real.log (n : ℝ)) =
    eval n (∏ i, twist (t i) ^ m i)
  have hexp (s : Finset ι) (g : ι → ℝ) :
      Circle.exp (∑ i ∈ s, g i) = ∏ i ∈ s, Circle.exp (g i) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => rw [sum_insert hi, prod_insert hi, Circle.exp_add, ih]
  rw [sum_mul, hexp, map_prod]
  apply prod_congr rfl
  intro i _
  rw [map_zpow, mul_assoc]
  change Circle.exp ((m i : ℝ) * (t i * Real.log (n : ℝ))) =
    Circle.exp (t i * Real.log (n : ℝ)) ^ m i
  exact Circle.exp_intCast_mul _ _

private theorem primitiveCombination {ι : Type} [Fintype ι]
    (χ : ι → ModelCharacter) (m : ι → ℤ) :
    ∃ (q : ℕ) (ξ : ModelCharacter), 0 < q ∧
      ∀ p, p.Prime → ¬ p ∣ q → characterStar ξ p = ∏ i, characterStar (χ i) p ^ m i := by
  classical
  let d (i : ι) := (χ i).level.val
  let q := ∏ i, d i
  have hq : 0 < q := prod_pos fun i _ => (χ i).level.pos
  let : NeZero q := ⟨hq.ne'⟩
  obtain ⟨ξ, _, _, hξ⟩ := PrimitiveParts.primitiveProduct d
    (fun i => dvd_prod_of_mem d (mem_univ i)) (fun i => (χ i).character) m
  refine ⟨q, ξ, hq, fun p hp hpd => ?_⟩
  have he (i : ι) : PrimitivePartsSpec.completeCharacter (χ i).character =
      characterStar (χ i) := PrimitiveParts.completeModelCharacter (χ i)
  simpa only [he] using hξ p hp hpd

private theorem sqrt_delta_pow (N : ℕ) (v w : Phase) (a : ℕ) :
    √(delta N (v ^ a) (w ^ a)) ≤ a * √(delta N v w) := by
  induction a with
  | zero => simp [delta, ShiftLimits.Phase.delta]
  | succ a ih =>
    rw [pow_succ, pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact (sqrt_delta_mul N _ _ _ _).trans (add_le_add_left ih _)

private theorem sqrt_delta_zpow (N : ℕ) (v w : Phase) (a : ℤ) :
    √(delta N (v ^ a) (w ^ a)) ≤ a.natAbs * √(delta N v w) := by
  cases a with
  | ofNat a => exact sqrt_delta_pow N v w a
  | negSucc a =>
    rw [zpow_negSucc, zpow_negSucc]
    change √(delta N (v ^ (a + 1)).conj (w ^ (a + 1)).conj) ≤ _
    unfold delta ShiftSpec.delta
    rw [delta_conj]
    exact sqrt_delta_pow N v w (a + 1)

private theorem sqrt_delta_prod {ι : Type} (s : Finset ι) (N : ℕ) (v w : ι → Phase) :
    √(delta N (∏ i ∈ s, v i) (∏ i ∈ s, w i)) ≤ ∑ i ∈ s, √(delta N (v i) (w i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [delta, ShiftLimits.Phase.delta]
  | insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi, sum_insert hi]
    exact (sqrt_delta_mul N _ _ _ _).trans (add_le_add_right ih _)

private theorem combinationBound {ι : Type} [Fintype ι] (N q : ℕ) (hq : 0 < q)
    (v : ι → Phase) (χ : ι → ModelCharacter) (t : ι → ℝ) (m : ι → ℤ)
    (ξ : ModelCharacter)
    (hξ : ∀ p, p.Prime → ¬ p ∣ q → characterStar ξ p = ∏ i, characterStar (χ i) p ^ m i)
    (C : ℝ) (hv : ∀ i, delta N (v i) (characterStar (χ i) * twist (t i)) ≤ C) :
    delta N (∏ i, v i ^ m i) (characterStar ξ * twist (∑ i, (m i : ℝ) * t i)) ≤
      ((∑ i, (m i).natAbs : ℕ) * √C + √(4 * (q : ℝ))) ^ 2 := by
  let a (i : ι) := characterStar (χ i) * twist (t i)
  let b := characterStar ξ * twist (∑ i, (m i : ℝ) * t i)
  have hb : delta N (∏ i, a i ^ m i) b ≤ 4 * (q : ℝ) := by
    apply delta_le_of_agree_above
    intro p hp _ hqp
    have hn : ¬ p ∣ q := fun hd => (Nat.not_le_of_gt hqp) (Nat.le_of_dvd hq hd)
    change eval p (∏ i, a i ^ m i) = eval p b
    simp only [b, twist_sum, a, mul_zpow, prod_mul_distrib]
    rw [(eval p).map_mul, (eval p).map_mul, map_prod, map_prod]
    simp_rw [(eval p).map_zpow]
    exact congrArg (· * ∏ i, eval p (twist (t i)) ^ m i) (hξ p hp hn).symm
  have hm : √(delta N (∏ i, v i ^ m i) (∏ i, a i ^ m i)) ≤
      (∑ i, (m i).natAbs : ℕ) * √C := by
    refine (sqrt_delta_prod univ N _ _).trans ?_
    rw [Nat.cast_sum, sum_mul]
    exact sum_le_sum fun i _ => (sqrt_delta_zpow N (v i) (a i) (m i)).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hv i)) (Nat.cast_nonneg _))
  have h := (sqrt_delta_triangle N (∏ i, v i ^ m i) (∏ i, a i ^ m i) b).trans
    (add_le_add hm (Real.sqrt_le_sqrt hb))
  exact (Real.sqrt_le_iff.mp h).2

theorem fixedCharacterCombinationsAtHeight : FixedCharacterCombinationsAtHeight := by
  intro ι _ N v χ t m D C K h
  obtain ⟨q, ξ, hq, hξ⟩ := primitiveCombination χ m
  refine ⟨ξ, ((∑ i, (m i).natAbs : ℕ) * √C + √(4 * (q : ℝ))) ^ 2, ?_⟩
  filter_upwards [h] with j hj
  refine ⟨combinationBound _ q hq v χ (fun i => t i j) m ξ hξ C (fun i => (hj i).1), ?_⟩
  calc
    |∑ i, (m i : ℝ) * t i j| ≤ ∑ i, |(m i : ℝ) * t i j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ((m i).natAbs : ℝ) * (K * ((N j : ℕ) : ℝ) ^ D) := by
      apply sum_le_sum
      intro i _
      rw [abs_mul]
      have hmabs : |(m i : ℝ)| = ((m i).natAbs : ℝ) := by
        cases m i with
        | ofNat n => simp
        | negSucc n =>
          simp only [Int.cast_negSucc, Int.natAbs_negSucc]
          rw [Nat.cast_succ, abs_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) n] :
            -((n : ℝ) + 1) ≤ 0), neg_neg]
      rw [hmabs]
      exact mul_le_mul_of_nonneg_left (hj i).2 (Nat.cast_nonneg _)
    _ = _ := by rw [← sum_mul, mul_assoc]

theorem fixedCharacterCombinations : FixedCharacterCombinations := by
  classical
  intro ι _ N v χ t m hN h
  choose c hc using fun i => (h i).2
  let C := ∑ i, max 0 (c i)
  have hiC (i : ι) : c i ≤ C := (le_max_right _ _).trans
    (single_le_sum (fun i _ => le_max_left 0 (c i)) (mem_univ i))
  have hall : ∀ᶠ j in atTop, ∀ i, _ := (Filter.eventually_all).2 hc
  obtain ⟨ξ, E, hE⟩ := fixedCharacterCombinationsAtHeight N v χ t m C C 1 (by
    filter_upwards [hall] with j hj i
    have hx1 : (1 : ℝ) ≤ ((N j : ℕ) : ℝ) := Nat.one_le_cast.mpr (N j).pos
    exact ⟨(hj i).1.trans (hiC i), by
      rw [one_mul]
      exact (hj i).2.trans (Real.rpow_le_rpow_of_exponent_le hx1 (hiC i))⟩)
  let A : ℕ := ∑ i, (m i).natAbs
  refine ⟨ξ, hN, max E (C + A), ?_⟩
  filter_upwards [hE, hN.eventually_ge_atTop 2] with j hj hjN
  let x := ((N j : ℕ) : ℝ)
  have hx : 2 ≤ x := Nat.ofNat_le_cast.mpr hjN
  have hx1 : 1 ≤ x := by linarith
  refine ⟨hj.1.trans (le_max_left _ _), ?_⟩
  calc
    |∑ i, (m i : ℝ) * t i j| ≤ A * x ^ C := by
      simpa only [A, Nat.cast_sum, mul_one] using hj.2
    _ ≤ x ^ (C + A) := by
      rw [Real.rpow_add (by positivity : 0 < x), Real.rpow_natCast, mul_comm (A : ℝ)]
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by positivity) _)
      calc
        (A : ℝ) ≤ (2 : ℝ) ^ A := by exact_mod_cast (Nat.lt_two_pow_self (n := A)).le
        _ ≤ x ^ A := pow_le_pow_left₀ (by norm_num) hx _
    _ ≤ x ^ max E (C + A) := Real.rpow_le_rpow_of_exponent_le hx1 (le_max_right _ _)

private theorem delta_mul_right (N : ℕ) (v w a : Phase) :
    delta N (v * a) (w * a) = delta N v w := by
  unfold delta ShiftSpec.delta ShiftLimits.Phase.delta
  apply sum_congr rfl
  intro p _
  rw [mul_eval, mul_eval, Circle.coe_mul, Circle.coe_mul, ← sub_mul, norm_mul,
    Circle.norm_coe, mul_one]

private theorem delta_div_right (N : ℕ) (v w : Phase) :
    delta N (v / w) 1 = delta N v w := by
  rw [← delta_mul_right N (v / w) 1 w, div_mul_cancel, one_mul]

private theorem delta_eq_sum_primes (N : ℕ) (v : Phase) :
    delta N v 1 =
      ∑ p ∈ ResidueSpec.primesThrough N, ‖(v p.val : ℂ) - 1‖ ^ 2 / (p.val : ℝ) := by
  classical
  let d (n : ℕ) := ‖(v n : ℂ) - 1‖ ^ 2 / (n : ℝ)
  change ShiftLimits.Phase.delta N v 1 = ∑ p ∈ (range (N + 1)).subtype Nat.Prime, d p.val
  rw [sum_subtype_eq_sum_filter (s := range (N + 1)) d]
  have hs : (Icc 1 N).filter Nat.Prime = (range (N + 1)).filter Nat.Prime := by
    ext p
    simp only [mem_filter, mem_Icc, mem_range]
    constructor
    · rintro ⟨⟨_, h⟩, hp⟩
      exact ⟨Nat.lt_succ_of_le h, hp⟩
    · rintro ⟨h, hp⟩
      exact ⟨⟨hp.one_lt.le, Nat.le_of_lt_succ h⟩, hp⟩
  rw [ShiftLimits.Phase.delta, hs]
  rfl

private theorem bounded_delta_of_admissible (v : Phase) (hv : AdmissiblePhase v) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N, delta N v 1 ≤ C := by
  change Summable (fun p : Nat.Primes => (Complex.arg (v p.val : ℂ)) ^ 2 / (p.val : ℝ)) at hv
  refine ⟨∑' p : Nat.Primes, (Complex.arg (v p.val : ℂ)) ^ 2 / (p.val : ℝ),
    tsum_nonneg (fun _ => by positivity), fun N => ?_⟩
  rw [delta_eq_sum_primes]
  refine (sum_le_sum ?_).trans (hv.sum_le_tsum _ (fun _ _ => by positivity))
  intro p _
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply sq_le_sq.mpr
  rw [abs_of_nonneg (norm_nonneg _)]
  have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := Complex.arg (v p.val : ℂ))
  rw [mul_comm Complex.I, ← Circle.coe_exp, Circle.exp_arg, Real.norm_eq_abs] at h
  exact h

private theorem admissible_of_bounded_delta (v : Phase) (C : ℝ)
    (hv : ∀ N, delta N v 1 ≤ C) : AdmissiblePhase v := by
  change Summable (fun p : Nat.Primes => (Complex.arg (v p.val : ℂ)) ^ 2 / (p.val : ℝ))
  apply summable_of_sum_le (c := (Real.pi ^ 2 / 4) * C) (fun p => by positivity)
  intro s
  let N := s.sup Subtype.val
  calc
    _ ≤ ∑ p ∈ s, (Real.pi ^ 2 / 4) * (‖(v p.val : ℂ) - 1‖ ^ 2 / (p.val : ℝ)) := by
      apply sum_le_sum
      intro p _
      rw [← mul_div_assoc, norm_sub_rev (v p.val : ℂ)]
      exact div_le_div_of_nonneg_right (angle_sq_le v p.val) (Nat.cast_nonneg _)
    _ ≤ (Real.pi ^ 2 / 4) * delta N v 1 := by
      rw [← mul_sum, delta_eq_sum_primes]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
      intro p hp
      exact mem_subtype.mpr (mem_range.mpr (Nat.lt_succ_of_le (le_sup hp)))
    _ ≤ _ := mul_le_mul_of_nonneg_left (hv N) (by positivity)

theorem exactCombinations : ExactCombinations := by
  classical
  intro ι _ v χ w t m h
  obtain ⟨q, ξ, hq, hξ⟩ := primitiveCombination χ m
  choose c hc hc' using fun i => bounded_delta_of_admissible (w i) (h i).1
  let C := ∑ i, c i
  let v' := ∏ i, v i ^ m i
  let s := ∑ i, (m i : ℝ) * t i
  let b := characterStar ξ * twist s
  let u := v' / b
  refine ⟨ξ, u, ?_, ?_⟩
  · apply admissible_of_bounded_delta u (((∑ i, (m i).natAbs : ℕ) * √C + √(4 * (q : ℝ))) ^ 2)
    intro N
    rw [show u = v' / b from rfl, delta_div_right]
    apply combinationBound N q hq v χ t m ξ hξ C
    intro i
    let a := characterStar (χ i) * twist (t i)
    have he : v i = w i * a := by rw [(h i).2]; unfold a; ac_rfl
    change delta N (v i) a ≤ C
    have hda := delta_mul_right N (w i) 1 a
    rw [one_mul] at hda
    rw [he, hda]
    exact (hc' i N).trans (single_le_sum (fun i _ => hc i) (mem_univ i))
  · change v' = characterStar ξ * (v' / b) * twist s
    rw [mul_right_comm, ← show b = characterStar ξ * twist s from rfl, mul_comm b,
      div_mul_cancel]

theorem simultaneousFixedCharacters : SimultaneousFixedCharacters := by
  classical
  intro ι _ N v χ t C hN h
  let B := ⌊C⌋₊
  have := finite_characters B
  let K := {ξ : ModelCharacter // (ξ.level : ℕ) ≤ B}
  have hf : ∀ᶠ j in atTop, ∃ ξ : ι → K,
      ∀ i, χ i j = (ξ i).val ∧
        delta (N j : ℕ) (v i) (characterStar (χ i j) * twist (t i j)) ≤ C ∧
        |t i j| ≤ ((N j : ℕ) : ℝ) ^ C := by
    filter_upwards [h] with j hj
    refine ⟨fun i => ⟨χ i j, Nat.le_floor ((χ i j).primitive ▸ (hj i).1)⟩, fun i => ?_⟩
    exact ⟨rfl, (hj i).2⟩
  obtain ⟨ξ, hξ⟩ := (frequently_exists.mp hf.frequently)
  obtain ⟨σ, hσ, hσξ⟩ := extraction_of_frequently_atTop hξ
  refine ⟨σ, fun i => (ξ i).val, hσ, fun i j => (hσξ j i).1, fun i => ?_⟩
  refine ⟨hN.comp hσ.tendsto_atTop, C, Eventually.of_forall fun j => ?_⟩
  simpa only [Function.comp_apply, ← (hσξ j i).1] using (hσξ j i).2

theorem exactPowersSubgroup : ExactPowersSubgroup := by
  intro f
  refine ⟨AddSubgroup.ofSub (exactPowers f) ?_ ?_, rfl⟩
  · refine ⟨0, trivialCharacter, 1, 0, ?_, ?_⟩
    · simp [ResidueSpec.AdmissiblePhase, ResidueSpec.SquareSummablePrimeWeights,
        ResidueSpec.principalAngle]
    · simp [trivialCharacter_star, twist_zero]
  · rintro a ⟨χ, w, t, ha⟩ b ⟨ψ, u, s, hb⟩
    obtain ⟨ξ, z, hz⟩ := exactCombinations (ι := Fin 2)
      ![f ^ a, f ^ b] ![χ, ψ] ![w, u] ![t, s] ![1, -1] (by
        intro i
        fin_cases i
        · exact ha
        · exact hb)
    rw [Fin.prod_univ_two] at hz
    change IsExactPretence ((f ^ a) ^ (1 : ℤ) * (f ^ b) ^ (-1 : ℤ)) ξ z _ at hz
    rw [zpow_one, zpow_neg_one, ← zpow_sub, sub_eq_add_neg] at hz
    exact ⟨ξ, z, _, hz⟩

theorem fixedCharacterPowersSubgroup : FixedCharacterPowersSubgroup := by
  intro f N hN
  refine ⟨AddSubgroup.ofSub {a | HasFixedCharacterApproximation (f ^ a) N} ?_ ?_,
    fun _ => Iff.rfl⟩
  · refine ⟨0, trivialCharacter, fun _ => 0, hN, 0, Eventually.of_forall fun j => ?_⟩
    simp [ShiftLimits.Phase.delta, trivialCharacter_star, twist_zero]
  · rintro a ⟨χ, t, ha⟩ b ⟨ψ, s, hb⟩
    obtain ⟨ξ, hz⟩ := fixedCharacterCombinations (ι := Fin 2) N
      ![f ^ a, f ^ b] ![χ, ψ] ![t, s] ![1, -1] hN (by
        intro i
        fin_cases i
        · exact ha
        · exact hb)
    rw [Fin.prod_univ_two] at hz
    change IsFixedCharacterApproximation ((f ^ a) ^ (1 : ℤ) * (f ^ b) ^ (-1 : ℤ)) N ξ _ at hz
    rw [zpow_one, zpow_neg_one, ← zpow_sub, sub_eq_add_neg] at hz
    exact ⟨ξ, _, hz⟩

theorem uniformPowersSubgroup : UniformPowersSubgroup :=
  ShiftLimits.uniformPowerApproximation_subgroup

end
end ComplexShiftLimits.ApproximationAlgebra
