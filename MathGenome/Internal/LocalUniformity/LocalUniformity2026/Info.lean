import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Info
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators ENNReal
open Finset

namespace LocalUniformity.Info
open InfoSpec hiding IsLaw entropy conditionalEntropy divergence relativeEntropy
  conditionalMutualInformation mutualInformation

noncomputable section

abbrev IsLaw := @InfoSpec.IsLaw
abbrev entropy := @InfoSpec.entropy
abbrev conditionalEntropy := @InfoSpec.conditionalEntropy
abbrev divergence := @InfoSpec.divergence
abbrev relativeEntropy := @InfoSpec.relativeEntropy
abbrev conditionalMutualInformation := @InfoSpec.conditionalMutualInformation
abbrev mutualInformation := @InfoSpec.mutualInformation

variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

private theorem mass_le_sum {f : A → ℝ} (hf : ∀ a, 0 ≤ f a) (a : A) :
    f a ≤ ∑ x, f x :=
  single_le_sum (fun i _ => hf i) (mem_univ a)

theorem entropy_nonneg : entropyNonnegStatement := by
  intro A _ p hp
  unfold InfoSpec.entropy
  apply neg_nonneg.mpr
  apply sum_nonpos
  intro a _
  have ha : p a ≤ 1 := hp.2 ▸ mass_le_sum hp.1 a
  exact mul_nonpos_of_nonneg_of_nonpos (hp.1 a) (Real.log_nonpos (hp.1 a) ha)

private theorem hellinger_point {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hc : 0 < p → 0 < q) :
    (Real.sqrt p - Real.sqrt q)^2 ≤ p * Real.log (p / q) + (q - p) := by
  rcases hp.eq_or_lt with rfl | hp
  · simp [Real.sq_sqrt hq]
  have hq' := hc hp
  have hratio : 0 < q / p := div_pos hq' hp
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hratio)
  rw [Real.log_sqrt hratio.le, Real.log_div hq'.ne' hp.ne',
    Real.sqrt_div hq] at h
  have hs : p * (Real.sqrt q / Real.sqrt p) = Real.sqrt p * Real.sqrt q := by
    field_simp [ne_of_gt (Real.sqrt_pos.2 hp)]
    nlinarith only [Real.sq_sqrt hp.le]
  have hm := mul_le_mul_of_nonneg_left h (show 0 ≤ 2 * p by positivity)
  rw [Real.log_div hp.ne' hq'.ne']
  nlinarith only [hm, hs, Real.sq_sqrt hp.le, Real.sq_sqrt hq]

theorem hellinger_le_divergence {p q : A → ℝ} (hp : IsLaw p) (hq : IsLaw q)
    (hc : Covers p q) :
    (∑ a, (Real.sqrt (p a) - Real.sqrt (q a)) ^ 2) ≤ divergence p q := by
  calc
    _ ≤ ∑ a, (p a * Real.log (p a / q a) + (q a - p a)) :=
      sum_le_sum fun a _ => hellinger_point (hp.1 a) (hq.1 a) (hc a)
    _ = _ := by rw [sum_add_distrib, sum_sub_distrib, hp.2, hq.2, sub_self, add_zero]; rfl

theorem divergence_nonneg {p q : A → ℝ} (hp : IsLaw p) (hq : IsLaw q)
    (hc : Covers p q) : 0 ≤ divergence p q :=
  (sum_nonneg fun _ _ => sq_nonneg _).trans (hellinger_le_divergence hp hq hc)

theorem relative_entropy_toReal {p q : A → ℝ} (hp : IsLaw p) (hq : IsLaw q)
    (hc : Covers p q) : (relativeEntropy p q).toReal = divergence p q := by
  classical
  simp only [relativeEntropy, InfoSpec.relativeEntropy, ite_eq_left hc,
    ENNReal.toReal_ofReal (divergence_nonneg hp hq hc)]

theorem hellinger_bound : hellingerBoundStatement := by
  intro A _ p q hp hq
  classical
  by_cases hc : Covers p q
  · simpa only [InfoSpec.relativeEntropy, ite_eq_left hc] using
      ENNReal.ofReal_le_ofReal (hellinger_le_divergence hp hq hc)
  · simp [InfoSpec.relativeEntropy, hc]

theorem l1_le_divergence {p q : A → ℝ} (hp : IsLaw p) (hq : IsLaw q)
    (hc : Covers p q) :
    (∑ a, |p a - q a|) ≤ 2 * Real.sqrt (divergence p q) := by
  let f := fun a => |Real.sqrt (p a) - Real.sqrt (q a)|
  let g := fun a => Real.sqrt (p a) + Real.sqrt (q a)
  have hf : (∑ a, f a ^ 2) ≤ divergence p q := by
    simpa [f, sq_abs] using hellinger_le_divergence hp hq hc
  have hg : (∑ a, g a ^ 2) ≤ 4 := calc
    _ ≤ ∑ a, 2 * (p a + q a) := sum_le_sum fun a _ => by
      dsimp [g]
      nlinarith only [Real.sq_sqrt (hp.1 a), Real.sq_sqrt (hq.1 a),
        sq_nonneg (Real.sqrt (p a) - Real.sqrt (q a))]
    _ = _ := by rw [← mul_sum, sum_add_distrib, hp.2, hq.2]; norm_num
  calc
    _ = ∑ a, f a * g a := by
      apply sum_congr rfl
      intro a _
      have h : p a - q a = (Real.sqrt (p a) - Real.sqrt (q a)) * g a := by
        dsimp [g]
        nlinarith only [Real.sq_sqrt (hp.1 a), Real.sq_sqrt (hq.1 a)]
      rw [h, abs_mul, abs_of_nonneg (show 0 ≤ g a by dsimp [g]; positivity)]
    _ ≤ Real.sqrt (∑ a, f a ^ 2) * Real.sqrt (∑ a, g a ^ 2) :=
      Real.sum_mul_le_sqrt_mul_sqrt univ f g
    _ ≤ Real.sqrt (divergence p q) * Real.sqrt 4 :=
      mul_le_mul (Real.sqrt_le_sqrt hf) (Real.sqrt_le_sqrt hg)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := by rw [show Real.sqrt 4 = 2 by
      have hs := Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)
      norm_num at hs ⊢
      exact hs, mul_comm]

theorem l1_bound : l1BoundStatement := by
  intro A _ p q hp hq
  classical
  by_cases hc : Covers p q
  · simp only [InfoSpec.relativeEntropy, ite_eq_left hc]
    have h := ENNReal.ofReal_le_ofReal (l1_le_divergence hp hq hc)
    rwa [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat,
      Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg (divergence_nonneg hp hq hc)
        (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h
  · simp [InfoSpec.relativeEntropy, hc]

theorem entropy_range : entropyRangeStatement := by
  intro A _ p hp
  classical
  let s := univ.filter fun a => 0 < p a
  have hzero (a : A) (ha : a ∉ s) : p a = 0 :=
    le_antisymm (le_of_not_gt (fun h => ha (mem_filter.mpr ⟨mem_univ a, h⟩))) (hp.1 a)
  have hsum : ∑ a ∈ s, p a = 1 :=
    (sum_subset (filter_subset _ _) fun a _ ha => hzero a ha).trans hp.2
  have hcard : 0 < (s.card : ℝ) := by
    have hs : s.Nonempty := by
      by_contra hn
      rw [not_nonempty_iff_eq_empty.mp hn, sum_empty] at hsum
      norm_num at hsum
    exact_mod_cast hs.card_pos
  let q : A → ℝ := fun a => if a ∈ s then 1 / (s.card : ℝ) else 0
  have hq : IsLaw q := by
    refine ⟨fun a => by dsimp [q]; split <;> positivity, ?_⟩
    change ∑ a, (if a ∈ s then 1 / (s.card : ℝ) else 0) = 1
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
    field_simp
  have hc : Covers p q := by
    intro a ha
    have hm : a ∈ s := mem_filter.mpr ⟨mem_univ a, ha⟩
    simpa [q, hm] using (one_div_pos.mpr hcard)
  have hd : divergence p q = -entropy p + Real.log (s.card : ℝ) := by
    unfold divergence entropy InfoSpec.divergence InfoSpec.entropy
    simp only [neg_neg]
    calc
      _ = ∑ a, (p a * Real.log (p a) + p a * Real.log (s.card : ℝ)) := by
        apply sum_congr rfl
        intro a _
        by_cases ha : a ∈ s
        · have hpa : 0 < p a := (mem_filter.mp ha).2
          rw [show q a = 1 / (s.card : ℝ) by simp [q, ha],
            show p a / (1 / (s.card : ℝ)) = p a * (s.card : ℝ) by simp [div_eq_mul_inv], Real.log_mul hpa.ne' hcard.ne', mul_add]
        · simp [hzero a ha]
      _ = _ := by rw [sum_add_distrib, ← sum_mul, hp.2, one_mul]
  have h := divergence_nonneg hp hq hc
  rw [hd] at h
  exact sub_nonneg.mp (by linarith : 0 ≤ Real.log (s.card : ℝ) - entropy p)

theorem left_marginal_isLaw {p : A × B → ℝ} (hp : IsLaw p) :
    IsLaw (leftMarginal p) :=
  ⟨fun a => sum_nonneg fun b _ => hp.1 (a, b),
    (Fintype.sum_prod_type p).symm.trans hp.2⟩

theorem right_marginal_isLaw {p : A × B → ℝ} (hp : IsLaw p) :
    IsLaw (rightMarginal p) :=
  ⟨fun b => sum_nonneg fun a _ => hp.1 (a, b),
    (Fintype.sum_prod_type_right p).symm.trans hp.2⟩

theorem product_isLaw {p : A → ℝ} {q : B → ℝ} (hp : IsLaw p) (hq : IsLaw q) :
    IsLaw (productLaw p q) := by
  refine ⟨fun ab => mul_nonneg (hp.1 ab.1) (hq.1 ab.2), ?_⟩
  rw [Fintype.sum_prod_type]
  simp [productLaw, ← mul_sum, hq.2, hp.2]

omit [Fintype B] in
private theorem right_nonneg {p : A × B → ℝ} (hp : ∀ ab, 0 ≤ p ab) (b : B) :
    0 ≤ rightMarginal p b :=
  sum_nonneg fun a _ => hp (a, b)

omit [Fintype B] in
private theorem given_nonneg {p : A × B → ℝ} (hp : ∀ ab, 0 ≤ p ab) (b : B) (a : A) :
    0 ≤ given p b a :=
  div_nonneg (hp (a,b)) (right_nonneg hp b)

omit [Fintype B] in
theorem given_isLaw {p : A × B → ℝ} (hp : ∀ ab, 0 ≤ p ab) {b : B}
    (hb : 0 < rightMarginal p b) : IsLaw (given p b) := by
  refine ⟨given_nonneg hp b, ?_⟩
  rw [show (∑ a, given p b a) = rightMarginal p b / rightMarginal p b by
    unfold given rightMarginal
    simp only [div_eq_mul_inv, sum_mul], div_self hb.ne']

omit [Fintype B] in
private theorem weighted_given_entropy (p : A × B → ℝ) (b : B)
    (hp : ∀ ab, 0 ≤ p ab) :
    rightMarginal p b * entropy (given p b) =
      -(∑ a, p (a,b) * Real.log (p (a,b))) +
        rightMarginal p b * Real.log (rightMarginal p b) := by
  let m := rightMarginal p b
  change m * entropy (given p b) = _ + m * Real.log m
  by_cases hm : m = 0
  · have hz (a : A) : p (a,b) = 0 :=
      le_antisymm (hm ▸ mass_le_sum (fun a => hp (a,b)) a) (hp (a,b))
    simp [hm, hz]
  · unfold entropy InfoSpec.entropy
    rw [mul_neg, mul_sum]
    have hpoint (a : A) :
        m * (given p b a * Real.log (given p b a)) =
          p (a,b) * Real.log (p (a,b)) - p (a,b) * Real.log m := by
      change m * (p (a,b) / m * Real.log (p (a,b) / m)) = _
      by_cases ha : p (a,b) = 0
      · simp [ha]
      rw [← mul_assoc, mul_div_cancel₀ _ hm, Real.log_div ha hm, mul_sub]
    simp_rw [hpoint, sum_sub_distrib, ← sum_mul]
    change -(_ - m * Real.log m) = _
    ring

private theorem chain_rule_nonneg (p : A × B → ℝ) (hp : ∀ ab, 0 ≤ p ab) :
    entropy p = entropy (rightMarginal p) + conditionalEntropy p := by
  unfold conditionalEntropy InfoSpec.conditionalEntropy
  simp_rw [weighted_given_entropy p _ hp]
  unfold entropy InfoSpec.entropy
  rw [Fintype.sum_prod_type_right, sum_add_distrib, sum_neg_distrib]
  ring

theorem chain_rule : chainRuleStatement := by
  intro A B _ _ p hp
  exact chain_rule_nonneg p hp.1

private theorem conditional_entropy_left (p : (A × B) × C → ℝ) :
    conditionalEntropy (leftConditioning p) =
      ∑ c, rightMarginal p c * entropy (leftMarginal (given p c)) := by
  unfold conditionalEntropy InfoSpec.conditionalEntropy
  have hm (c : C) : rightMarginal (leftConditioning p) c = rightMarginal p c := by
    unfold rightMarginal leftConditioning
    rw [Fintype.sum_prod_type]
  simp only [hm]
  congr 1
  funext c
  congr 2
  funext a
  rw [given, hm]
  change (∑ x, p ((a,x),c)) / _ = ∑ x, p ((a,x),c) / _
  simp only [div_eq_mul_inv, sum_mul]

private theorem conditional_entropy_right (p : (A × B) × C → ℝ) :
    conditionalEntropy (rightConditioning p) =
      ∑ c, rightMarginal p c * entropy (rightMarginal (given p c)) := by
  unfold conditionalEntropy InfoSpec.conditionalEntropy
  have hm (c : C) : rightMarginal (rightConditioning p) c = rightMarginal p c := by
    unfold rightMarginal rightConditioning
    rw [Fintype.sum_prod_type_right]
  simp only [hm]
  congr 1
  funext c
  congr 2
  funext b
  rw [given, hm]
  change (∑ x, p ((x,b),c)) / _ = ∑ x, p ((x,b),c) / _
  simp only [div_eq_mul_inv, sum_mul]

private theorem conditional_entropy_refine (p : (A × B) × C → ℝ)
    (hp : ∀ abc, 0 ≤ p abc) :
    conditionalEntropy (reassociate p) =
      ∑ c, rightMarginal p c * conditionalEntropy (given p c) := by
  unfold conditionalEntropy InfoSpec.conditionalEntropy
  rw [Fintype.sum_prod_type_right]
  apply sum_congr rfl
  intro c _
  rw [mul_sum]
  let m := rightMarginal p c
  by_cases hm : m = 0
  · have hz (ab : A × B) : p (ab,c) = 0 :=
      le_antisymm (hm ▸ mass_le_sum (fun ab => hp (ab,c)) ab) (hp (ab,c))
    simp [rightMarginal, reassociate, hz]
  · apply sum_congr rfl
    intro b _
    have hw : rightMarginal (given p c) b = rightMarginal (reassociate p) (b,c) / m := by
      unfold rightMarginal given reassociate
      simp only [div_eq_mul_inv, sum_mul]
      rfl
    have hg : given (given p c) b = given (reassociate p) (b,c) := by
      funext a
      change (p ((a,b),c) / m) / rightMarginal (given p c) b = _
      rw [hw]
      change (_ / m) / (_ / m) = _ / _
      rw [div_div_div_cancel_right₀ hm]
      rfl
    rw [hg, hw, ← mul_assoc]
    change _ = (m * (_ / m)) * _
    rw [mul_div_cancel₀ _ hm]

theorem conditional_chain_rule :
    conditionalChainRuleStatement := by
  intro A B C _ _ _ p hp
  change conditionalEntropy p =
    conditionalEntropy (rightConditioning p) + conditionalEntropy (reassociate p)
  rw [conditional_entropy_right, conditional_entropy_refine p hp.1]
  unfold conditionalEntropy InfoSpec.conditionalEntropy
  rw [← sum_add_distrib]
  exact sum_congr rfl fun c _ => by
    rw [← mul_add]
    exact congrArg (rightMarginal p c * ·) (chain_rule_nonneg _ (given_nonneg hp.1 c))

theorem product_marginals_cover {p : A × B → ℝ} (hp : ∀ ab, 0 ≤ p ab) :
    Covers p (productLaw (leftMarginal p) (rightMarginal p)) := by
  rintro ⟨a, b⟩ hab
  exact mul_pos
    (hab.trans_le (mass_le_sum (fun b => hp (a,b)) b))
    (hab.trans_le (mass_le_sum (fun a => hp (a,b)) a))

private theorem mutual_information_as_entropies (p : A × B → ℝ)
    (hp : ∀ ab, 0 ≤ p ab) :
    mutualInformation p = entropy (leftMarginal p) + entropy (rightMarginal p) - entropy p := by
  have h := chain_rule_nonneg p hp
  unfold mutualInformation InfoSpec.mutualInformation
  change entropy (leftMarginal p) - conditionalEntropy p = _
  linarith

theorem mutual_information_eq_divergence (p : A × B → ℝ) (hp : ∀ ab, 0 ≤ p ab) :
    mutualInformation p = divergence p (productLaw (leftMarginal p) (rightMarginal p)) := by
  rw [mutual_information_as_entropies p hp]
  symm
  have hpoint (ab : A × B) :
      p ab * Real.log (p ab / productLaw (leftMarginal p) (rightMarginal p) ab) =
        p ab * Real.log (p ab) -
          p ab * Real.log (leftMarginal p ab.1) -
          p ab * Real.log (rightMarginal p ab.2) := by
    rcases ab with ⟨a,b⟩
    by_cases hz : p (a,b) = 0
    · simp [hz]
    have hpos : 0 < p (a,b) := lt_of_le_of_ne (hp (a,b)) (Ne.symm hz)
    have hl : 0 < leftMarginal p a := hpos.trans_le (mass_le_sum (fun b => hp (a,b)) b)
    have hr : 0 < rightMarginal p b := hpos.trans_le (mass_le_sum (fun a => hp (a,b)) a)
    rw [productLaw, Real.log_div hz (mul_pos hl hr).ne', Prod.fst, Prod.snd,
      Real.log_mul hl.ne' hr.ne']
    ring
  unfold divergence InfoSpec.divergence
  simp_rw [hpoint, sum_sub_distrib]
  have hl : (∑ ab, p ab * Real.log (leftMarginal p ab.1)) = -entropy (leftMarginal p) := by
    unfold entropy InfoSpec.entropy
    rw [Fintype.sum_prod_type, neg_neg]
    apply sum_congr rfl
    intro a _
    exact (sum_mul univ (fun y => p (a,y)) (Real.log (leftMarginal p a))).symm
  have hr : (∑ ab, p ab * Real.log (rightMarginal p ab.2)) = -entropy (rightMarginal p) := by
    unfold entropy InfoSpec.entropy
    rw [Fintype.sum_prod_type_right, neg_neg]
    apply sum_congr rfl
    intro b _
    exact (sum_mul univ (fun x => p (x,b)) (Real.log (rightMarginal p b))).symm
  rw [hl, hr]
  unfold entropy InfoSpec.entropy
  ring

theorem mutual_information_nonneg {p : A × B → ℝ} (hp : IsLaw p) :
    0 ≤ mutualInformation p := by
  rw [mutual_information_eq_divergence p hp.1]
  exact divergence_nonneg hp (product_isLaw (left_marginal_isLaw hp) (right_marginal_isLaw hp))
    (product_marginals_cover hp.1)

theorem entropy_conditioning_decreases {p : A × B → ℝ} (hp : IsLaw p) :
    conditionalEntropy p ≤ entropy (leftMarginal p) :=
  sub_nonneg.mp (mutual_information_nonneg hp)

theorem entropy_subadditive {p : A × B → ℝ} (hp : IsLaw p) :
    entropy p ≤ entropy (leftMarginal p) + entropy (rightMarginal p) := by
  have h := mutual_information_nonneg hp
  rwa [mutual_information_as_entropies p hp.1, sub_nonneg] at h

theorem conditional_entropy_nonneg {p : A × B → ℝ} (hp : IsLaw p) :
    0 ≤ conditionalEntropy p := by
  unfold conditionalEntropy InfoSpec.conditionalEntropy
  apply sum_nonneg
  intro b _
  rcases (right_nonneg hp.1 b).eq_or_lt with hz | hpos
  · simp [← hz]
  exact mul_nonneg hpos.le (entropy_nonneg _ (given_isLaw hp.1 hpos))

private theorem conditional_mi_average (p : (A × B) × C → ℝ)
    (hp : ∀ abc, 0 ≤ p abc) :
    conditionalMutualInformation p =
      ∑ c, rightMarginal p c * mutualInformation (given p c) := by
  unfold conditionalMutualInformation InfoSpec.conditionalMutualInformation
  change conditionalEntropy (leftConditioning p) - conditionalEntropy (reassociate p) = _
  rw [conditional_entropy_left, conditional_entropy_refine p hp, ← sum_sub_distrib]
  exact sum_congr rfl fun c _ => (mul_sub ..).symm

theorem conditional_divergence :
    conditionalDivergenceStatement := by
  intro A B C _ _ _ p hp
  change conditionalMutualInformation p = _
  rw [conditional_mi_average p hp.1]
  exact sum_congr rfl fun c _ =>
    congrArg (rightMarginal p c * ·) (mutual_information_eq_divergence _ (given_nonneg hp.1 c))

theorem conditional_divergence_toReal (p : (A × B) × C → ℝ) (hp : IsLaw p) :
    conditionalMutualInformation p =
      ∑ c, rightMarginal p c *
        (relativeEntropy (given p c)
          (productLaw (leftMarginal (given p c)) (rightMarginal (given p c)))).toReal := by
  rw [show conditionalMutualInformation p = _ from conditional_divergence p hp]
  apply sum_congr rfl
  intro c _
  rcases (right_nonneg hp.1 c).eq_or_lt with hz | hpos
  · simp [← hz]
  have h := given_isLaw hp.1 hpos
  rw [relative_entropy_toReal h (product_isLaw (left_marginal_isLaw h) (right_marginal_isLaw h))
    (product_marginals_cover h.1)]

theorem mutual_information_symm (p : A × B → ℝ) (hp : ∀ ab, 0 ≤ p ab) :
    mutualInformation p = mutualInformation (swap p) := by
  rw [mutual_information_as_entropies p hp, mutual_information_as_entropies (swap p) (fun ba => hp _)]
  have hswap : entropy (swap p) = entropy p := by
    unfold entropy InfoSpec.entropy
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type_right (f := fun ab => p ab * Real.log (p ab))]
    rfl
  rw [hswap]
  change entropy (leftMarginal p) + entropy (rightMarginal p) - entropy p =
    entropy (rightMarginal p) + entropy (leftMarginal p) - entropy p
  rw [add_comm]

theorem conditional_symmetry :
    conditionalSymmetryStatement := by
  intro A B C _ _ _ p hp
  change conditionalMutualInformation p = conditionalMutualInformation (swapGiven p)
  rw [conditional_mi_average p hp.1, conditional_mi_average (swapGiven p) (fun bac => hp.1 _)]
  apply sum_congr rfl
  intro c _
  have hm : rightMarginal (swapGiven p) c = rightMarginal p c := by
    unfold rightMarginal swapGiven
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type_right (f := fun ab => p (ab,c))]
  have hg : given (swapGiven p) c = swap (given p c) := by
    funext ba
    simp only [given, hm, swap, swapGiven]
  rw [hm, hg, ← mutual_information_symm _ (given_nonneg hp.1 c)]

theorem conditional_nonneg :
    conditionalNonnegStatement := by
  intro A B C _ _ _ p hp
  change 0 ≤ conditionalMutualInformation p
  rw [conditional_mi_average p hp.1]
  apply sum_nonneg
  intro c _
  rcases (right_nonneg hp.1 c).eq_or_lt with hz | hpos
  · simp [← hz]
  exact mul_nonneg hpos.le (mutual_information_nonneg (given_isLaw hp.1 hpos))

theorem conditioning_monotone :
    conditioningMonotoneStatement := by
  intro A B C _ _ _ p hp
  exact sub_nonneg.mp (conditional_nonneg p hp)

theorem conditional_subadditive :
    conditionalSubadditiveStatement := by
  intro A B C _ _ _ p hp
  calc
    _ = conditionalEntropy (rightConditioning p) + conditionalEntropy (reassociate p) :=
      conditional_chain_rule p hp
    _ ≤ _ := by
      rw [add_comm]
      exact add_le_add_left (conditioning_monotone p hp) _

theorem empty_conditioning : emptyConditioningStatement := by
  intro A B _ _ p hp
  change conditionalMutualInformation (withUnit p) = mutualInformation p
  rw [conditional_mi_average (withUnit p) (fun abu => hp.1 abu.1)]
  have hm : rightMarginal (withUnit p) () = 1 := hp.2
  have hg : given (withUnit p) () = p := by
    funext ab
    simp [given, hm, withUnit]
  simp [hm, hg]

theorem norm_expectation_sub_le (p q : A → ℝ) (g : A → ℂ) (M : ℝ)
    (hM : ∀ a, ‖g a‖ ≤ M) :
    ‖expectation p g - expectation q g‖ ≤ (∑ a, |p a - q a|) * M := by
  unfold expectation
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ a, ‖(p a : ℂ) * g a - (q a : ℂ) * g a‖ := norm_sum_le _ _
    _ ≤ ∑ a, |p a - q a| * M := by
      apply sum_le_sum
      intro a _
      rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hM a) (abs_nonneg _)
    _ = _ := (sum_mul ..).symm

theorem norm_le_test_norm (g : A → ℂ) (a : A) : ‖g a‖ ≤ testNorm g := by
  exact_mod_cast (Finset.le_sup (f := fun x => ‖g x‖₊) (Finset.mem_univ a))

theorem expectation_comparison : expectationComparisonStatement := by
  intro A B _ _ p g hp
  let q := productLaw (leftMarginal p) (rightMarginal p)
  have hq : IsLaw q := product_isLaw (left_marginal_isLaw hp) (right_marginal_isLaw hp)
  have h := l1_le_divergence hp hq (product_marginals_cover hp.1)
  rw [← mutual_information_eq_divergence p hp.1] at h
  calc
    _ ≤ (∑ a, |p a - q a|) * testNorm g :=
      norm_expectation_sub_le p q g _ (norm_le_test_norm g)
    _ ≤ (2 * Real.sqrt (mutualInformation p)) * testNorm g :=
      mul_le_mul_of_nonneg_right h (NNReal.coe_nonneg _)
    _ = _ := by ring

end

end LocalUniformity.Info
