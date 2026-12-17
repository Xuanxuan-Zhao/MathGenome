import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.CosetTest
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.BinomialPhases
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.MaskInterpolation
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Data.Int.NatAbs

open scoped BigOperators
open Polynomial

namespace ComplexShiftLimits

abbrev IsMaskIntegral := MaskInterpolationSpec.IsMaskIntegral
abbrev maskPeriod := MaskInterpolationSpec.maskPeriod
abbrev maskWeight := MaskInterpolationSpec.maskWeight

private theorem pureMaskRatio (B : Set Nat.Primes) (k : ℕ) (χ : ResidueSpec.ModelCharacter)
    (w : ShiftSpec.Phase) (h : ∀ p ∈ B, ¬ p.val ∣ (χ.level : ℕ))
    (a x : ZMod (comparisonModulus B k χ χ : ℕ)) :
    comparisonRatio B k χ χ w w a x = 1 := by
  classical
  change CosetTestSpec.comparisonRatio B k χ χ w w a x = 1
  unfold CosetTestSpec.comparisonRatio CosetTestSpec.comparisonCentre
  simp only [sub_self, zero_div, Finset.sum_const_zero, neg_zero, Circle.exp_zero, one_mul]
  apply Finset.prod_eq_one
  intro p hp
  have hpB := ((memLiveModulusPrimes B k (χ.level.lcm χ.level) p).1 hp).1
  have hp' : p.val ∉ (χ.level : ℕ).primeFactors :=
    fun hm => h p hpB (Nat.mem_primeFactors.1 hm).2.1
  simp [CosetTestSpec.residuePrimeCharacter, hp']

private theorem exp_turn_eq_one (t : ℝ) :
    Circle.exp (2 * Real.pi * t) = 1 ↔ ∃ z : ℤ, t = (z : ℝ) := by
  rw [Circle.exp_eq_one]
  have hp : 2 * Real.pi ≠ 0 := by positivity
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z, mul_left_cancel₀ hp ?_⟩
    simpa [mul_comm] using hz
  · rintro ⟨z, rfl⟩
    exact ⟨z, mul_comm ..⟩

theorem pureMaskPhases : MaskInterpolationSpec.pureMaskPhasesStatement := by
  intro B k χ w h
  ext t
  change (∃ c, c ∈ comparisonCandidates B k χ χ w w ∧ leadingDifference k c.2 = t) ↔ _
  constructor
  · rintro ⟨⟨a, Q⟩, ⟨_, hQ, htest⟩, ht⟩
    change leadingDifference k Q = t at ht
    change ∀ n : ℤ, IsUnit (n : ZMod (comparisonModulus B k χ χ : ℕ)) → Q n = comparisonRatio B k χ χ w w a n at htest
    obtain ⟨P, hP, hQP⟩ := phasePolynomialRealAngle k Q hQ
    let R := C ((2 * Real.pi)⁻¹) * P
    have hR : R.natDegree ≤ k :=
      (natDegree_C_mul_le _ _).trans hP
    have he (n : ℤ) : 2 * Real.pi * R.eval (n : ℝ) = P.eval (n : ℝ) := by
      simp only [R, eval_mul, eval_C]
      rw [← mul_assoc, mul_inv_cancel₀ (by positivity : 2 * Real.pi ≠ 0), one_mul]
    refine ⟨R, hR, fun n hn => (exp_turn_eq_one _).1 ?_, ?_⟩
    · rw [he, ← congrFun hQP n, htest n hn, pureMaskRatio B k χ w h]
    · rw [← ht, hQP, (realPolynomialPhase k P hP).2.2, show
          2 * Real.pi * ((k.factorial : ℝ) * R.coeff k) = (k.factorial : ℝ) * P.coeff k by
        dsimp only [R]
        rw [coeff_C_mul, mul_left_comm, ← mul_assoc (2 * Real.pi),
          mul_inv_cancel₀ (by positivity : 2 * Real.pi ≠ 0), one_mul]]
  · rintro ⟨R, hR, hint, rfl⟩
    let P := C (2 * Real.pi) * R
    have hP : P.natDegree ≤ k := (natDegree_C_mul_le _ _).trans hR
    obtain ⟨_, hQ, ht⟩ := realPolynomialPhase k P hP
    refine ⟨⟨0, fun n : ℤ => Circle.exp (P.eval (n : ℝ))⟩, ⟨?_, hQ, ?_⟩, ?_⟩
    · intro p hp
      exact (ZMod.castHom hp _).map_zero
    · intro n hn
      change Circle.exp (P.eval (n : ℝ)) = comparisonRatio B k χ χ w w 0 n
      rw [pureMaskRatio B k χ w h]
      simpa only [P, eval_mul, eval_C] using (exp_turn_eq_one _).2 (hint n hn)
    · change leadingDifference k (fun n : ℤ => Circle.exp (P.eval (n : ℝ))) = _
      rw [ht]
      dsimp only [P]
      rw [coeff_C_mul, mul_left_comm (k.factorial : ℝ)]

private theorem pow_index_le {p : ℕ} (hp : p.Prime) (s : ℕ) : s + 1 ≤ p ^ s := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [pow_succ]
    have h := Nat.mul_le_mul ih hp.two_le
    omega

private theorem index_le_maskPeriod (L : ℕ+) {p : ℕ} (hp : p.Prime) (s : ℕ) :
    s + 1 ≤ maskPeriod L p s := by
  change s + 1 ≤ (if p ∣ (L : ℕ) then p ^ s * (p - 1) else p ^ (s + 1))
  split
  · exact (pow_index_le hp s).trans (Nat.le_mul_of_pos_right _ (by have := hp.two_le; omega))
  · exact (Nat.le_succ _).trans (pow_index_le hp _)

/-- The bound is unchanged if more prime powers are included in the sum. -/
theorem maskWeight_eq_sum {L : ℕ+} {p k b : ℕ} (hp : p.Prime) (hb : k + 1 ≤ b) :
    maskWeight L k p = ∑ s ∈ Finset.range b, k / maskPeriod L p s := by
  change (∑ s ∈ Finset.range (k + 1), k / maskPeriod L p s) = _
  apply Finset.sum_subset (Finset.range_mono hb)
  intro s _ hs
  have hks : k < s + 1 := by
    simp only [Finset.mem_range, not_lt] at hs
    omega
  exact Nat.div_eq_of_lt (hks.trans_le (index_le_maskPeriod L hp s))

private theorem nat_mod_block (a : ℕ) {b d r : ℕ} (hb : 0 < b) (hr : r < d) :
    (a * d + r) % (b * d) = a % b * d + r := by
  have hd : 0 < d := by omega
  have ha := Nat.mul_lt_mul_of_pos_right (Nat.mod_lt a hb) hd
  have hs := Nat.mul_le_mul_right d (Nat.succ_le_of_lt (Nat.mod_lt a hb))
  rw [Nat.succ_mul] at hs
  have hrd : r < b * d := by
    calc
      r < d := hr
      _ ≤ b * d := Nat.le_mul_of_pos_left _ hb
  have hsum : a % b * d + r < b * d := by omega
  rw [Nat.add_mod, Nat.mul_mod_mul_right, Nat.mod_eq_of_lt hrd, Nat.mod_eq_of_lt hsum]

private theorem block_eq_iff {d a b r t : ℕ} (hr : r < d) (ht : t < d) :
    a * d + r = b * d + t ↔ a = b ∧ r = t := by
  constructor
  · intro h
    have hh := congrArg (· % d) h
    simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt ht] at hh
    refine ⟨Nat.eq_of_mul_eq_mul_right (show 0 < d by omega) ?_, hh⟩
    omega
  · rintro ⟨rfl, rfl⟩
    rfl

/-- The increasing enumeration of positive integers prime to `p`. -/
private def unitNode (p i : ℕ) : ℕ :=
  i / (p - 1) * p + (i % (p - 1) + 1)

private theorem unitNode_not_dvd {p : ℕ} (hp : p.Prime) (i : ℕ) : ¬ p ∣ unitNode p i := by
  have hr := Nat.mod_lt i (show 0 < p - 1 by have := hp.two_le; omega)
  rw [Nat.dvd_iff_mod_eq_zero, unitNode, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem unitNode_modEq {p : ℕ} (hp : p.Prime) (s i j : ℕ) :
    unitNode p i ≡ unitNode p j [MOD p ^ (s + 1)] ↔ i ≡ j [MOD p ^ s * (p - 1)] := by
  have hd : 0 < p - 1 := by have := hp.two_le; omega
  have hb : 0 < p ^ s := pow_pos hp.pos _
  have hi := Nat.mod_lt i hd
  have hj := Nat.mod_lt j hd
  have hm (a : ℕ) : a % (p ^ s * (p - 1)) =
      a / (p - 1) % p ^ s * (p - 1) + a % (p - 1) := by
    conv_lhs => congr; rw [← Nat.div_add_mod' a (p - 1)]
    exact nat_mod_block _ hb (Nat.mod_lt _ hd)
  unfold Nat.ModEq unitNode
  rw [pow_succ, nat_mod_block _ hb (show i % (p - 1) + 1 < p by omega),
    nat_mod_block _ hb (show j % (p - 1) + 1 < p by omega),
    hm i, hm j, block_eq_iff hi hj,
    block_eq_iff (show i % (p - 1) + 1 < p by omega)
      (show j % (p - 1) + 1 < p by omega)]
  simp

theorem maskInterpolationNodes : MaskInterpolationSpec.maskInterpolationNodesStatement := by
  intro L k p hp
  let M := ordCompl[p] (L : ℕ)
  let v : ℕ → ℕ := if p ∣ (L : ℕ) then unitNode p else id
  let c : ∀ i : Fin (k + 1), {n : ℕ // n ≡ v i.val [MOD p ^ (k + 1)] ∧ n ≡ 1 [MOD M]} :=
    fun i => Nat.chineseRemainder ((Nat.coprime_pow_left_iff (by omega) p M).2
      (Nat.coprime_ordCompl hp L.ne_zero)) (v i.val) 1
  let n : Fin (k + 1) → ℕ := fun i => (c i).val
  have hv (s i j : ℕ) :
      v i ≡ v j [MOD p ^ (s + 1)] ↔ i ≡ j [MOD maskPeriod L p s] := by
    by_cases h : p ∣ (L : ℕ)
    · simpa [v, MaskInterpolationSpec.maskPeriod, h] using unitNode_modEq hp s i j
    · simp [v, MaskInterpolationSpec.maskPeriod, h]
  have hsmall (s : ℕ) (hs : s ≤ k) (i j : Fin (k + 1)) :
      n i ≡ n j [MOD p ^ (s + 1)] ↔ i.val ≡ j.val [MOD maskPeriod L p s] := by
    have hd : p ^ (s + 1) ∣ p ^ (k + 1) := pow_dvd_pow p (by omega)
    have hi := (c i).prop.1.of_dvd hd
    have hj := (c j).prop.1.of_dvd hd
    exact ⟨fun h => (hv s _ _).1 (hi.symm.trans (h.trans hj)),
      fun h => hi.trans (((hv s _ _).2 h).trans hj.symm)⟩
  have hb (s : ℕ) (hs : k ≤ s) (i j : Fin (k + 1)) :
      i.val ≡ j.val [MOD maskPeriod L p s] ↔ i = j := by
    have hi : i.val < maskPeriod L p s := (i.isLt.trans_le (by omega)).trans_le
      (index_le_maskPeriod L hp s)
    have hj : j.val < maskPeriod L p s := (j.isLt.trans_le (by omega)).trans_le
      (index_le_maskPeriod L hp s)
    simp [Nat.ModEq, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj, Fin.ext_iff]
  refine ⟨n, fun i j h => (hb k le_rfl i j).1 ((hsmall k le_rfl i j).1 (h ▸ Nat.ModEq.refl _)),
    ?_, ?_⟩
  · intro i
    rw [ZMod.isUnit_iff_coprime]
    have hM : (n i).Coprime M := by
      have hc : (n i).gcd M = (1 : ℕ).gcd M := (c i).prop.2.gcd_eq
      simpa [Nat.Coprime] using hc
    rw [← Nat.ordProj_mul_ordCompl_eq_self (L : ℕ) p, Nat.coprime_mul_iff_right]
    refine ⟨?_, hM⟩
    by_cases h : p ∣ (L : ℕ)
    · have he := (c i).prop.1.of_dvd (dvd_pow_self p (by omega : k + 1 ≠ 0))
      have hn : ¬ p ∣ n i := by
        intro hh
        have hh' : n i ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.2 hh
        exact unitNode_not_dvd hp i.val
          (Nat.modEq_zero_iff_dvd.1 (by simpa [v, h] using he.symm.trans hh'))
      exact hp.coprime_pow_of_not_dvd hn
    · have hf : (L : ℕ).factorization p = 0 :=
        (Nat.factorization_eq_zero_iff _ _).2 (Or.inr (Or.inl h))
      change (n i).Coprime (p ^ (L : ℕ).factorization p)
      simp [hf]
  · intro s i j
    by_cases hs : s ≤ k
    · exact hsmall s hs i j
    · refine ⟨fun h => (hb s (by omega) i j).2 ?_, fun h => ?_⟩
      · apply (hb k le_rfl i j).1
        exact (hsmall k le_rfl i j).1 (h.of_dvd (pow_dvd_pow p (by omega)))
      · obtain rfl := (hb s (by omega) i j).1 h
        exact Nat.ModEq.refl _

private theorem degree_lt_nodes {F : Type*} [Semiring F] {k : ℕ} {P : F[X]}
    (hP : P.natDegree ≤ k) : P.degree < ((Finset.univ : Finset (Fin (k + 1))).card : WithBot ℕ) := by
  simpa using (degree_le_of_natDegree_le hP).trans_lt
    (show (k : WithBot ℕ) < ((k + 1 : ℕ) : WithBot ℕ) by exact_mod_cast Nat.lt_succ_self k)

theorem maskPolynomialRational : MaskInterpolationSpec.maskPolynomialRationalStatement := by
  classical
  intro L k R hR hInt
  obtain ⟨n, hn, hunit, _⟩ := maskInterpolationNodes L k 2 Nat.prime_two
  have hvals (i : Fin (k + 1)) : ∃ z : ℤ, R.eval (n i : ℝ) = (z : ℝ) := by
    simpa using hInt (n i : ℤ) (by simpa using hunit i)
  choose z hz using hvals
  let S := Lagrange.interpolate Finset.univ (fun i => (n i : ℚ)) (fun i => (z i : ℚ))
  have hq : Function.Injective (fun i => (n i : ℚ)) := fun i j h => hn (by simpa only [Nat.cast_inj] using h)
  have hr : Function.Injective (fun i => (n i : ℝ)) := fun i j h => hn (by simpa only [Nat.cast_inj] using h)
  have hS : S.natDegree ≤ k := by
    apply natDegree_le_of_degree_le
    simpa [S] using Lagrange.degree_interpolate_le (s := Finset.univ)
      (fun i => (z i : ℚ)) hq.injOn
  refine ⟨S, hS, Polynomial.eq_of_degrees_lt_of_eval_index_eq Finset.univ hr.injOn
    (degree_lt_nodes (natDegree_map_le.trans hS)) (degree_lt_nodes hR) ?_⟩
  intro i hi
  rw [hz i]
  have he := Lagrange.eval_interpolate_at_node (s := Finset.univ) (r := fun j => (z j : ℚ))
    hq.injOn hi
  change S.eval (n i : ℚ) = (z i : ℚ) at he
  simpa using congrArg (Rat.castHom ℝ) he

private theorem modEq_card_bound {k q : ℕ} (i : Fin (k + 1)) :
    ({j ∈ (Finset.univ : Finset (Fin (k + 1))).erase i | i.val ≡ j.val [MOD q]} : Finset _).card ≤ k / q := by
  classical
  let A := (Finset.univ : Finset (Fin (k + 1))).filter (fun j => i.val ≡ j.val [MOD q])
  have hi : i ∈ A := Finset.mem_filter.2 ⟨Finset.mem_univ _, Nat.ModEq.refl _⟩
  -- Each quotient can occur at most once in a fixed residue class.
  have hA : A.card ≤ k / q + 1 := by
    rw [← Finset.card_range (k / q + 1)]
    refine Finset.card_le_card_of_injOn (fun j : Fin (k + 1) => j.val / q) ?_ ?_
    · intro j hj
      exact Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right (by have := j.isLt; omega)))
    · intro j hj l hl he
      apply Fin.ext
      apply (Nat.ext_div_modEq_iff q _ _).2
      exact ⟨he, ((Finset.mem_filter.1 hj).2).symm.trans (Finset.mem_filter.1 hl).2⟩
  rw [show {j ∈ (Finset.univ : Finset (Fin (k + 1))).erase i | i.val ≡ j.val [MOD q]} =
      A.erase i by ext j; simp [A, and_comm]]
  rw [Finset.card_erase_of_mem hi]
  simpa using Nat.sub_le_sub_right hA 1

private theorem difference_factorization {L : ℕ+} {k p : ℕ} (hp : p.Prime)
    (n : Fin (k + 1) → ℕ) (hn : Function.Injective n)
    (hmod : ∀ s i j, n i ≡ n j [MOD p ^ (s + 1)] ↔ i.val ≡ j.val [MOD maskPeriod L p s])
    (i : Fin (k + 1)) :
    (∏ j ∈ (Finset.univ : Finset (Fin (k + 1))).erase i,
      ((n i : ℤ) - (n j : ℤ)).natAbs).factorization p ≤ maskWeight L k p := by
  classical
  let A := (Finset.univ : Finset (Fin (k + 1))).erase i
  let d (j : Fin (k + 1)) := ((n i : ℤ) - (n j : ℤ)).natAbs
  have hd (j) (hj : j ∈ A) : d j ≠ 0 := by
    have hij := (Finset.mem_erase.1 hj).1
    simpa [d, sub_eq_zero, eq_comm (a := n i)] using (fun h => hij (hn h) : n j ≠ n i)
  have hdiv (j s) : p ^ (s + 1) ∣ d j ↔ i.val ≡ j.val [MOD maskPeriod L p s] := by
    rw [← hmod s i j, Nat.ModEq.comm, Nat.modEq_iff_dvd]
    simp [d, ← Int.natAbs_dvd_natAbs]
  -- At exponent k + 1 the index period already separates all nodes.
  have he (j) (hj : j ∈ A) : (d j).factorization p ≤ k := by
    by_contra! h
    have hc := (hdiv j k).1 ((hp.pow_dvd_iff_le_factorization (hd j hj)).2 h)
    have hb := index_le_maskPeriod L hp k
    apply (Finset.mem_erase.1 hj).1
    apply Fin.ext
    have hi : i.val < maskPeriod L p k := i.isLt.trans_le hb
    have hj' : j.val < maskPeriod L p k := j.isLt.trans_le hb
    simpa [Nat.ModEq, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj'] using hc.symm
  change (∏ j ∈ A, d j).factorization p ≤ _
  rw [Nat.factorization_prod_apply hd]
  calc
    ∑ j ∈ A, (d j).factorization p =
        ∑ j ∈ A, ∑ s ∈ Finset.range (k + 1),
          if i.val ≡ j.val [MOD maskPeriod L p s] then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.sum_boole]
      have hf : ((Finset.range (k + 1)).filter
          (fun s => i.val ≡ j.val [MOD maskPeriod L p s])) =
          Finset.range ((d j).factorization p) := by
        ext s
        rw [Finset.mem_filter, ← hdiv, hp.pow_dvd_iff_le_factorization (hd j hj)]
        simp only [Finset.mem_range]
        have := he j hj
        omega
      simp [hf]
    _ ≤ maskWeight L k p := by
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro s hs
      rw [Finset.sum_boole]
      exact modEq_card_bound i

private theorem sum_den_factorization {ι : Type*} {p W : ℕ}
    (s : Finset ι) (f : ι → ℚ) (h : ∀ i ∈ s, (f i).den.factorization p ≤ W) :
    (∑ i ∈ s, f i).den.factorization p ≤ W := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    refine ((Nat.factorization_le_iff_dvd (Rat.den_ne_zero _)
      (Nat.lcm_ne_zero (Rat.den_ne_zero _) (Rat.den_ne_zero _))).2
      (Rat.add_den_dvd_lcm (f i) (∑ j ∈ s, f j)) p).trans ?_
    rw [Nat.factorization_lcm (Rat.den_ne_zero _) (Rat.den_ne_zero _), Finsupp.sup_apply]
    exact max_le (h i (Finset.mem_insert_self ..)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem maskCoefficientDenominator : MaskInterpolationSpec.maskCoefficientDenominatorStatement := by
  classical
  intro L k p S hp hS hInt
  obtain ⟨n, hn, hunit, hmod⟩ := maskInterpolationNodes L k p hp
  have hq : Function.Injective (fun i => (n i : ℚ)) := fun i j h => hn (by simpa only [Nat.cast_inj] using h)
  have hcoeff := Lagrange.coeff_eq_sum (s := Finset.univ) hq.injOn (degree_lt_nodes hS)
  simp only [Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel] at hcoeff
  rw [hcoeff]
  apply sum_den_factorization
  intro i hi
  obtain ⟨z, hz⟩ := hInt (n i : ℤ) (by simpa using hunit i)
  have he : S.eval (n i : ℚ) = (z : ℚ) := by
    apply (Rat.castHom ℝ).injective
    simpa using hz
  let D : ℤ := ∏ j ∈ (Finset.univ : Finset (Fin (k + 1))).erase i, ((n i : ℤ) - (n j : ℤ))
  have hD : D ≠ 0 := Finset.prod_ne_zero_iff.2 fun j hj => by
    simpa [sub_eq_zero, eq_comm (a := n i)] using
      (fun h => (Finset.mem_erase.1 hj).1 (hn h) : n j ≠ n i)
  have hcast : (D : ℚ) = ∏ j ∈ (Finset.univ : Finset (Fin (k + 1))).erase i,
      ((n i : ℚ) - (n j : ℚ)) := by simp [D]
  rw [he, ← hcast, Rat.intCast_div_eq_divInt]
  have hden : (Rat.divInt z D).den ∣ D.natAbs := by
    simpa using Int.natAbs_dvd_natAbs.2 (Rat.den_dvd z D)
  have hDabs : D.natAbs ≠ 0 := by simpa using hD
  have hbound := ((Nat.factorization_le_iff_dvd (Rat.den_ne_zero _) hDabs).2 hden) p
  refine hbound.trans ?_
  have hprod : D.natAbs = ∏ j ∈ (Finset.univ : Finset (Fin (k + 1))).erase i,
      ((n i : ℤ) - (n j : ℤ)).natAbs := map_prod Int.natAbsHom _ _
  rw [hprod]
  exact difference_factorization hp n hn hmod i

end ComplexShiftLimits
