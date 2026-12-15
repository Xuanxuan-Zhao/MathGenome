import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApDivergence
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApDivergenceChain
import Batteries.Tactic.OpenPrivate

open scoped ENNReal

namespace OrdinaryV89

open private correctedTerm correctedTerm_nonneg relativeEntropy_eq_sum_correctedTerm
  covers_tsum from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApDivergence

noncomputable abbrev conditionalRow := @ApDivergenceChainSpec.conditionalRow

variable {α β : Type*}

private theorem marginal_eq_tsum (p : α × β → ℝ) (a : α) :
    mergeLetters Prod.fst p a = ∑' b, p (a, b) := by
  let e : β ≃ {z : α × β // z.1 = a} :=
    { toFun := fun b => ⟨(a, b), rfl⟩
      invFun := fun z => z.1.2
      left_inv := fun _ => rfl
      right_inv := fun ⟨⟨c, b⟩, hc⟩ => by
        change c = a at hc
        subst c
        rfl }
  exact (e.tsum_eq (fun z => p z)).symm

private theorem summable_row {p : α × β → ℝ} (hp : IsProbabilityVector p) (a : α) :
    Summable (fun b => p (a, b)) :=
  hp.summable.comp_injective (fun _ _ h => congrArg Prod.snd h)

private theorem le_marginal {p : α × β → ℝ} (hp : IsProbabilityVector p) (a : α) (b : β) :
    p (a, b) ≤ mergeLetters Prod.fst p a := by
  rw [marginal_eq_tsum]
  exact (summable_row hp a).le_tsum b (fun c _ => hp.1 (a, c))

private theorem marginal_mul_conditionalRow {p : α × β → ℝ} (hp : IsProbabilityVector p)
    (a : α) (b : β) : mergeLetters Prod.fst p a * conditionalRow p a b = p (a, b) := by
  by_cases h : mergeLetters Prod.fst p a = 0
  · rw [h, zero_mul]
    exact le_antisymm (hp.1 _) ((le_marginal hp a b).trans_eq h)
  · change mergeLetters Prod.fst p a * (p (a, b) / mergeLetters Prod.fst p a) = p (a, b)
    field_simp

private theorem conditionalRow_isProbabilityVector {p : α × β → ℝ} (hp : IsProbabilityVector p)
    {a : α} (ha : 0 < mergeLetters Prod.fst p a) :
    IsProbabilityVector (conditionalRow p a) := by
  have hnonneg b : 0 ≤ conditionalRow p a b := div_nonneg (hp.1 _) ha.le
  refine ⟨hnonneg, ?_⟩
  rw [← ENNReal.ofReal_tsum_of_nonneg hnonneg]
  · change ENNReal.ofReal (∑' b, p (a, b) / mergeLetters Prod.fst p a) = 1
    rw [tsum_div_const, ← marginal_eq_tsum, div_self ha.ne', ENNReal.ofReal_one]
  · change Summable (fun b => p (a, b) / mergeLetters Prod.fst p a)
    simpa only [div_eq_mul_inv] using
      (summable_row hp a).mul_right (mergeLetters Prod.fst p a)⁻¹

private theorem marginal_covers {p q : α × β → ℝ} (hp : IsProbabilityVector p)
    (hq : IsProbabilityVector q) (h : Covers p q) :
    Covers (mergeLetters Prod.fst p) (mergeLetters Prod.fst q) := by
  intro a ha
  rw [marginal_eq_tsum] at ha ⊢
  exact covers_tsum (fun b => hp.1 (a, b)) (fun b => hq.1 (a, b))
    (summable_row hq a) (fun b => h (a, b)) ha

private theorem relativeEntropy_eq_top_of_not_covers {γ : Type*} {p q : γ → ℝ}
    (h : ¬ Covers p q) : relativeEntropy p q = ⊤ := by
  simp [relativeEntropy, ApEntropyDefsSpec.relativeEntropy, h]

theorem relativeEntropy_chainRule_of_uncovered_marginal [Countable α] [Countable β]
    {p q : α × β → ℝ} (hp : IsProbabilityVector p) (hq : IsProbabilityVector q)
    (h : ¬ Covers (mergeLetters Prod.fst p) (mergeLetters Prod.fst q)) :
    relativeEntropy p q = ⊤ ∧
      (relativeEntropy (mergeLetters Prod.fst p) (mergeLetters Prod.fst q) +
        ∑' a, ENNReal.ofReal (mergeLetters Prod.fst p a) *
          relativeEntropy (conditionalRow p a) (conditionalRow q a)) = ⊤ := by
  exact ⟨relativeEntropy_eq_top_of_not_covers (fun hj => h (marginal_covers hp hq hj)),
    by rw [relativeEntropy_eq_top_of_not_covers h, top_add]⟩

/-- Add nonnegative linear terms to balance the scalar logarithm identity.
Their sums are finite and cancel after summing over a conditional probability row. -/
private theorem correctedTerm_product (x y u v : ℝ) (hx : 0 < x) (hy : 0 < y)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : 0 < u → 0 < v) :
    ENNReal.ofReal (correctedTerm (x * u) (y * v)) +
        (ENNReal.ofReal y * ENNReal.ofReal u + ENNReal.ofReal x * ENNReal.ofReal v) =
      (ENNReal.ofReal (correctedTerm x y) * ENNReal.ofReal u +
        ENNReal.ofReal x * ENNReal.ofReal (correctedTerm u v)) +
        (ENNReal.ofReal y * ENNReal.ofReal v + ENNReal.ofReal x * ENNReal.ofReal u) := by
  have hxy := correctedTerm_nonneg hx.le hy.le (fun _ => hy)
  have hc := correctedTerm_nonneg hu hv huv
  have hj := correctedTerm_nonneg (mul_nonneg hx.le hu) (mul_nonneg hy.le hv)
    (fun h => mul_pos hy (huv (pos_of_mul_pos_right h hx.le)))
  rw [← ENNReal.ofReal_mul hy.le, ← ENNReal.ofReal_mul hx.le,
    ← ENNReal.ofReal_mul hxy, ← ENNReal.ofReal_mul hx.le,
    ← ENNReal.ofReal_mul hy.le, ← ENNReal.ofReal_mul hx.le,
    ← ENNReal.ofReal_add (mul_nonneg hy.le hu) (mul_nonneg hx.le hv),
    ← ENNReal.ofReal_add (mul_nonneg hxy hu) (mul_nonneg hx.le hc),
    ← ENNReal.ofReal_add (mul_nonneg hy.le hv) (mul_nonneg hx.le hu),
    ← ENNReal.ofReal_add hj (add_nonneg (mul_nonneg hy.le hu) (mul_nonneg hx.le hv)),
    ← ENNReal.ofReal_add (add_nonneg (mul_nonneg hxy hu) (mul_nonneg hx.le hc))
      (add_nonneg (mul_nonneg hy.le hv) (mul_nonneg hx.le hu))]
  congr 1
  unfold correctedTerm relativeEntropyTerm ApEntropyDefsSpec.relativeEntropyTerm
  rcases hu.eq_or_lt with rfl | hu
  · ring
  · have hratio : x * u / (y * v) = (x / y) * (u / v) := by ring
    rw [hratio, Real.log_mul (div_ne_zero hx.ne' hy.ne') (div_ne_zero hu.ne' (huv hu).ne')]
    ring

private theorem sum_correctedTerm_product [Countable β] (x y : ℝ) (hx : 0 < x) (hy : 0 < y)
    {u v : β → ℝ} (hu : IsProbabilityVector u) (hv : IsProbabilityVector v)
    (h : Covers u v) :
    (∑' b, ENNReal.ofReal (correctedTerm (x * u b) (y * v b))) =
      ENNReal.ofReal (correctedTerm x y) + ENNReal.ofReal x * relativeEntropy u v := by
  have hs := tsum_congr (L := SummationFilter.unconditional β) (fun b =>
    correctedTerm_product x y (u b) (v b) hx hy (hu.1 b) (hv.1 b) (h b))
  simp only [ENNReal.tsum_add, ENNReal.tsum_mul_left, hu.2, hv.2, mul_one] at hs
  rw [relativeEntropy_eq_sum_correctedTerm hu hv h]
  exact (ENNReal.add_left_inj (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,
    ENNReal.ofReal_ne_top⟩)).mp hs

private theorem sum_correctedTerm_row [Countable β] {p q : α × β → ℝ}
    (hp : IsProbabilityVector p) (hq : IsProbabilityVector q) (h : Covers p q) (a : α)
    (ha : 0 ≤ mergeLetters Prod.fst p a) :
    (∑' b, ENNReal.ofReal (correctedTerm (p (a, b)) (q (a, b)))) =
      ENNReal.ofReal (correctedTerm (mergeLetters Prod.fst p a) (mergeLetters Prod.fst q a)) +
        ENNReal.ofReal (mergeLetters Prod.fst p a) *
          relativeEntropy (conditionalRow p a) (conditionalRow q a) := by
  rcases ha.eq_or_lt with ha | ha
  · have hp0 b : p (a, b) = 0 :=
      le_antisymm ((le_marginal hp a b).trans_eq ha.symm) (hp.1 _)
    simp only [← ha, ENNReal.ofReal_zero, zero_mul, add_zero, hp0, correctedTerm,
      relativeEntropyTerm, ApEntropyDefsSpec.relativeEntropyTerm, zero_add, sub_zero]
    rw [marginal_eq_tsum]
    exact (ENNReal.ofReal_tsum_of_nonneg (fun b => hq.1 (a, b)) (summable_row hq a)).symm
  · have hqa := marginal_covers hp hq h a ha
    have hc : Covers (conditionalRow p a) (conditionalRow q a) := by
      intro b hb
      have hpab : 0 < p (a, b) := by
        rw [← marginal_mul_conditionalRow hp a b]
        exact mul_pos ha hb
      exact div_pos (h (a, b) hpab) hqa
    calc
      _ = ∑' b, ENNReal.ofReal (correctedTerm
          (mergeLetters Prod.fst p a * conditionalRow p a b)
          (mergeLetters Prod.fst q a * conditionalRow q a b)) :=
        tsum_congr fun b => by rw [marginal_mul_conditionalRow hp, marginal_mul_conditionalRow hq]
      _ = _ := sum_correctedTerm_product _ _ ha hqa (conditionalRow_isProbabilityVector hp ha)
        (conditionalRow_isProbabilityVector hq hqa) hc

theorem relativeEntropy_chainRule [Countable α] [Countable β] {p q : α × β → ℝ}
    (hp : IsProbabilityVector p) (hq : IsProbabilityVector q) :
    relativeEntropy p q =
      relativeEntropy (mergeLetters Prod.fst p) (mergeLetters Prod.fst q) +
        ∑' a, ENNReal.ofReal (mergeLetters Prod.fst p a) *
          relativeEntropy (conditionalRow p a) (conditionalRow q a) := by
  classical
  by_cases hm : Covers (mergeLetters Prod.fst p) (mergeLetters Prod.fst q)
  · by_cases hj : Covers p q
    · have hpm := mergeLetters_isProbabilityVector Prod.fst hp
      have hqm := mergeLetters_isProbabilityVector Prod.fst hq
      rw [relativeEntropy_eq_sum_correctedTerm hp hq hj,
        relativeEntropy_eq_sum_correctedTerm hpm hqm hm, ENNReal.tsum_prod', ← ENNReal.tsum_add]
      exact tsum_congr fun a => sum_correctedTerm_row hp hq hj a (hpm.1 a)
    · have hex : ∃ z, ∃ (_ : 0 < p z), ¬ 0 < q z := by
        simpa only [Covers, ApEntropyDefsSpec.Covers, not_forall, not_imp] using hj
      obtain ⟨⟨a, b⟩, hpab, hqab⟩ := hex
      have hpa := hpab.trans_le (le_marginal hp a b)
      have hqa := hm a hpa
      have hc : ¬ Covers (conditionalRow p a) (conditionalRow q a) := by
        intro h
        exact hqab (by
          rw [← marginal_mul_conditionalRow hq a b]
          exact mul_pos hqa (h b (div_pos hpab hpa)))
      have hs : (∑' a, ENNReal.ofReal (mergeLetters Prod.fst p a) *
          relativeEntropy (conditionalRow p a) (conditionalRow q a)) = ⊤ := by
        apply ENNReal.tsum_eq_top_of_eq_top
        refine ⟨a, ?_⟩
        rw [relativeEntropy_eq_top_of_not_covers hc, ENNReal.mul_top]
        exact ENNReal.ofReal_pos.mpr hpa |>.ne'
      rw [relativeEntropy_eq_top_of_not_covers hj, hs, add_top]
  · obtain ⟨hl, hr⟩ := relativeEntropy_chainRule_of_uncovered_marginal hp hq hm
    rw [hl, hr]

end OrdinaryV89
