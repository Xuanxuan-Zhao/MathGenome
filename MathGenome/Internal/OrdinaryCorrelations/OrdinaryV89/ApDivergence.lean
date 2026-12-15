import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApEntropyDefs
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApDivergence

open scoped ENNReal

namespace OrdinaryV89

noncomputable abbrev mergeLetters := @ApDivergenceSpec.mergeLetters
noncomputable abbrev applyKernel := @ApDivergenceSpec.applyKernel

variable {α β : Type*}

/-- A supporting affine bound for the relative entropy summand at ratio `r`. -/
private theorem term_lower {x y r : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hr : 0 < r)
    (hxy : 0 < x → 0 < y) :
    x * Real.log r + x - y * r ≤ relativeEntropyTerm x y := by
  rcases hx.eq_or_lt with rfl | hx
  · simpa [relativeEntropyTerm, ApEntropyDefsSpec.relativeEntropyTerm] using
      (neg_nonpos.mpr (mul_nonneg hy hr.le))
  have hy' := hxy hx
  have h := Real.log_le_sub_one_of_pos (div_pos (mul_pos hy' hr) hx)
  rw [Real.log_div (mul_ne_zero hy'.ne' hr.ne') hx.ne', Real.log_mul hy'.ne' hr.ne'] at h
  have hm := mul_le_mul_of_nonneg_left h hx.le
  have he : x * (y * r / x) = y * r := by field_simp
  simp only [mul_sub, mul_one, he] at hm
  unfold relativeEntropyTerm ApEntropyDefsSpec.relativeEntropyTerm
  rw [Real.log_div hx.ne' hy'.ne']
  linarith

theorem relativeEntropy_negativePart_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    max 0 (-relativeEntropyTerm x y) ≤ y / Real.exp 1 := by
  refine max_le (div_nonneg hy (Real.exp_pos _).le) ?_
  rcases hy.eq_or_lt with rfl | hy
  · simp [relativeEntropyTerm, ApEntropyDefsSpec.relativeEntropyTerm]
  have h := term_lower hx hy.le (Real.exp_pos (-1)) (fun _ => hy)
  rw [Real.log_exp, Real.exp_neg, ← div_eq_mul_inv] at h
  linarith

theorem relativeEntropy_negativePartSum_le [Countable α] (p q : α → ℝ) (hp : ∀ a, 0 ≤ p a)
    (hq : IsProbabilityVector q) :
    (∑' a, ENNReal.ofReal (-relativeEntropyTerm (p a) (q a))) ≤
      ENNReal.ofReal (1 / Real.exp 1) := by
  calc
    _ ≤ ∑' a, ENNReal.ofReal (q a / Real.exp 1) :=
      ENNReal.tsum_le_tsum fun a => ENNReal.ofReal_le_ofReal
        ((le_max_right _ _).trans (relativeEntropy_negativePart_le (hp a) (hq.1 a)))
    _ = _ := by
      simp only [div_eq_mul_inv, ENNReal.ofReal_mul (hq.1 _), ENNReal.tsum_mul_right,
        hq.2, one_mul]

private noncomputable def correctedTerm (x y : ℝ) : ℝ :=
  relativeEntropyTerm x y + y - x

private theorem correctedTerm_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxy : 0 < x → 0 < y) : 0 ≤ correctedTerm x y := by
  have h := term_lower hx hy zero_lt_one hxy
  simp only [Real.log_one, mul_zero, zero_add, mul_one] at h
  unfold correctedTerm
  linarith

private theorem ofReal_correctedTerm_add {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxy : 0 < x → 0 < y) :
    ENNReal.ofReal (correctedTerm x y) +
      ENNReal.ofReal (-relativeEntropyTerm x y) + ENNReal.ofReal x =
    ENNReal.ofReal (relativeEntropyTerm x y) + ENNReal.ofReal y := by
  have hc := correctedTerm_nonneg hx hy hxy
  by_cases ht : 0 ≤ relativeEntropyTerm x y
  · rw [ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr ht), add_zero,
      ← ENNReal.ofReal_add hc hx, ← ENNReal.ofReal_add ht hy]
    congr 1
    unfold correctedTerm
    ring
  · have ht' := le_of_not_ge ht
    rw [ENNReal.ofReal_eq_zero.mpr ht', zero_add,
      ← ENNReal.ofReal_add hc (neg_nonneg.mpr ht'),
      ← ENNReal.ofReal_add (add_nonneg hc (neg_nonneg.mpr ht')) hx]
    congr 1
    unfold correctedTerm
    ring

private theorem sum_correctedTerm_add {p q : α → ℝ} (hp : IsProbabilityVector p)
    (hq : IsProbabilityVector q) (h : Covers p q) :
    (∑' a, ENNReal.ofReal (correctedTerm (p a) (q a))) +
      (∑' a, ENNReal.ofReal (-relativeEntropyTerm (p a) (q a))) =
    (∑' a, ENNReal.ofReal (relativeEntropyTerm (p a) (q a))) := by
  have hs := tsum_congr (L := SummationFilter.unconditional α) (fun a => ofReal_correctedTerm_add (hp.1 a) (hq.1 a) (h a))
  simp only [ENNReal.tsum_add, hp.2, hq.2] at hs
  exact (ENNReal.add_left_inj ENNReal.one_ne_top).mp hs

theorem relativeEntropy_parts_le [Countable α] {p q : α → ℝ} (hp : IsProbabilityVector p)
    (hq : IsProbabilityVector q) (h : Covers p q) :
    (∑' a, ENNReal.ofReal (-relativeEntropyTerm (p a) (q a))) ≤
      (∑' a, ENNReal.ofReal (relativeEntropyTerm (p a) (q a))) := by
  rw [← sum_correctedTerm_add hp hq h]
  exact le_add_of_nonneg_left zero_le

/-- Rewriting in nonnegative summands permits arbitrary regrouping even when
the divergence is infinite. -/
private theorem relativeEntropy_eq_sum_correctedTerm [Countable α] {p q : α → ℝ}
    (hp : IsProbabilityVector p) (hq : IsProbabilityVector q) (h : Covers p q) :
    relativeEntropy p q = ∑' a, ENNReal.ofReal (correctedTerm (p a) (q a)) := by
  have hn : (∑' a, ENNReal.ofReal (-relativeEntropyTerm (p a) (q a))) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (relativeEntropy_negativePartSum_le p q hp.1 hq)
  unfold relativeEntropy ApEntropyDefsSpec.relativeEntropy
  rw [ite_eq_left h, ← sum_correctedTerm_add hp hq h, ENNReal.add_sub_cancel_right hn]

private theorem covers_tsum {p q : α → ℝ} (hp : ∀ a, 0 ≤ p a) (hq : ∀ a, 0 ≤ q a)
    (hqs : Summable q) (h : Covers p q) (hpos : 0 < ∑' a, p a) :
    0 < ∑' a, q a := by
  by_contra! hnonpos
  have hzero (a : α) : p a = 0 := by
    refine le_antisymm (le_of_not_gt fun ha => ?_) (hp a)
    exact (not_lt_of_ge ((hqs.le_tsum a fun b _ => hq b).trans hnonpos)) (h a ha)
  simp [hzero] at hpos

/-- The countable log-sum inequality in nonnegative summands, for one block. -/
private theorem correctedTerm_tsum_le {p q : α → ℝ}
    (hp : ∀ a, 0 ≤ p a) (hq : ∀ a, 0 ≤ q a) (hps : Summable p) (hqs : Summable q)
    (h : Covers p q) :
    ENNReal.ofReal (correctedTerm (∑' a, p a) (∑' a, q a)) ≤
      ∑' a, ENNReal.ofReal (correctedTerm (p a) (q a)) := by
  by_cases hp0 : (∑' a, p a) = 0
  · have hpzero (a : α) : p a = 0 :=
      le_antisymm ((hps.le_tsum a fun b _ => hp b).trans_eq hp0) (hp a)
    rw [hp0]
    simp only [hpzero, correctedTerm, relativeEntropyTerm,
      ApEntropyDefsSpec.relativeEntropyTerm, zero_mul, zero_add, sub_zero]
    exact (ENNReal.ofReal_tsum_of_nonneg hq hqs).le
  have hp' := lt_of_le_of_ne (tsum_nonneg hp) (Ne.symm hp0)
  have hq' := covers_tsum hp hq hqs h hp'
  let r := (∑' a, p a) / (∑' a, q a)
  have hr : 0 < r := div_pos hp' hq'
  by_cases htop : (∑' a, ENNReal.ofReal (correctedTerm (p a) (q a))) = ⊤
  · rw [htop]
    exact le_top
  have hc (a : α) := correctedTerm_nonneg (hp a) (hq a) (h a)
  have hcs : Summable (fun a => correctedTerm (p a) (q a)) := by
    simpa only [ENNReal.toReal_ofReal (hc _)] using ENNReal.summable_toReal htop
  rw [← ENNReal.ofReal_tsum_of_nonneg hc hcs]
  apply ENNReal.ofReal_le_ofReal
  have hl (a : α) : p a * Real.log r + q a * (1 - r) ≤ correctedTerm (p a) (q a) := by
    have ha := term_lower (hp a) (hq a) hr (h a)
    unfold correctedTerm
    linarith
  have hsum := ((hps.mul_right (Real.log r)).add (hqs.mul_right (1 - r))).tsum_le_tsum hl hcs
  rw [(hps.mul_right _).tsum_add (hqs.mul_right _), tsum_mul_right, tsum_mul_right] at hsum
  have he : (∑' a, q a) * r = (∑' a, p a) := by
    dsimp [r]
    field_simp
  unfold correctedTerm relativeEntropyTerm ApEntropyDefsSpec.relativeEntropyTerm
  change (∑' a, p a) * Real.log r + (∑' a, q a) - (∑' a, p a) ≤ _
  rwa [mul_sub, mul_one, he, ← add_sub_assoc] at hsum

private theorem ofReal_mergeLetters (f : α → β) {p : α → ℝ}
    (hp : IsProbabilityVector p) (b : β) :
    ENNReal.ofReal (mergeLetters f p b) = ∑' a : {a // f a = b}, ENNReal.ofReal (p a) :=
  ENNReal.ofReal_tsum_of_nonneg (fun a => hp.1 a) (hp.summable.subtype _)

theorem mergeLetters_isProbabilityVector [Countable α] [Countable β]
    (f : α → β) {p : α → ℝ}
    (hp : IsProbabilityVector p) : IsProbabilityVector (mergeLetters f p) := by
  refine ⟨fun b => tsum_nonneg (fun a => hp.1 a), ?_⟩
  simp only [ofReal_mergeLetters f hp]
  exact (ENNReal.tsum_fiberwise (fun a => ENNReal.ofReal (p a)) f).trans hp.2

theorem relativeEntropy_mergeLetters_le [Countable α] [Countable β]
    (f : α → β) {p q : α → ℝ}
    (hp : IsProbabilityVector p) (hq : IsProbabilityVector q) :
    relativeEntropy (mergeLetters f p) (mergeLetters f q) ≤ relativeEntropy p q := by
  classical
  by_cases h : Covers p q
  · have hm : Covers (mergeLetters f p) (mergeLetters f q) := by
      intro b
      exact covers_tsum (fun a : {a // f a = b} => hp.1 a) (fun a => hq.1 a)
        (hq.summable.subtype _) (fun a => h a)
    rw [relativeEntropy_eq_sum_correctedTerm hp hq h,
      relativeEntropy_eq_sum_correctedTerm (mergeLetters_isProbabilityVector f hp)
        (mergeLetters_isProbabilityVector f hq) hm,
      ← ENNReal.tsum_fiberwise _ f]
    exact ENNReal.tsum_le_tsum fun b =>
      correctedTerm_tsum_le (fun a : {a // f a = b} => hp.1 a) (fun a => hq.1 a)
        (hp.summable.subtype _) (hq.summable.subtype _) (fun a => h a)
  · simp [relativeEntropy, ApEntropyDefsSpec.relativeEntropy, h]

private def jointLaw (K : α → β → ℝ) (p : α → ℝ) (z : α × β) :=
  p z.1 * K z.1 z.2

private theorem jointLaw_isProbabilityVector (K : α → β → ℝ) {p : α → ℝ}
    (hK : ∀ a, IsProbabilityVector (K a)) (hp : IsProbabilityVector p) :
    IsProbabilityVector (jointLaw K p) := by
  refine ⟨fun z => mul_nonneg (hp.1 z.1) ((hK z.1).1 z.2), ?_⟩
  rw [ENNReal.tsum_prod']
  simp only [jointLaw, ENNReal.ofReal_mul (hp.1 _), ENNReal.tsum_mul_left,
    (hK _).2, mul_one]
  exact hp.2

private theorem merge_jointLaw (K : α → β → ℝ) (p : α → ℝ) :
    mergeLetters Prod.snd (jointLaw K p) = applyKernel K p := by
  funext b
  let e : α ≃ {z : α × β // z.2 = b} :=
    { toFun := fun a => ⟨(a, b), rfl⟩
      invFun := fun z => z.1.1
      left_inv := fun _ => rfl
      right_inv := fun ⟨⟨a, c⟩, hc⟩ => by
        change c = b at hc
        subst c
        rfl }
  exact (e.tsum_eq (fun z => jointLaw K p z)).symm

theorem applyKernel_isProbabilityVector [Countable α] [Countable β]
    (K : α → β → ℝ) {p : α → ℝ}
    (hK : ∀ a, IsProbabilityVector (K a)) (hp : IsProbabilityVector p) :
    IsProbabilityVector (applyKernel K p) := by
  rw [← merge_jointLaw]
  exact mergeLetters_isProbabilityVector _ (jointLaw_isProbabilityVector K hK hp)

private theorem correctedTerm_mul (x y c : ℝ) :
    correctedTerm (x * c) (y * c) = correctedTerm x y * c := by
  by_cases hc : c = 0
  · simp [hc, correctedTerm, relativeEntropyTerm, ApEntropyDefsSpec.relativeEntropyTerm]
  · unfold correctedTerm relativeEntropyTerm ApEntropyDefsSpec.relativeEntropyTerm
    rw [mul_div_mul_right _ _ hc]
    ring

private theorem relativeEntropy_jointLaw [Countable α] [Countable β]
    (K : α → β → ℝ) {p q : α → ℝ}
    (hK : ∀ a, IsProbabilityVector (K a)) (hp : IsProbabilityVector p)
    (hq : IsProbabilityVector q) (h : Covers p q) :
    relativeEntropy (jointLaw K p) (jointLaw K q) = relativeEntropy p q := by
  have hj : Covers (jointLaw K p) (jointLaw K q) := by
    intro z hz
    have hpz : 0 < p z.1 :=
      pos_of_mul_pos_left hz ((hK z.1).1 z.2)
    have hKz : 0 < K z.1 z.2 := pos_of_mul_pos_right hz (hp.1 z.1)
    exact mul_pos (h z.1 hpz) hKz
  rw [relativeEntropy_eq_sum_correctedTerm (jointLaw_isProbabilityVector K hK hp)
    (jointLaw_isProbabilityVector K hK hq) hj, relativeEntropy_eq_sum_correctedTerm hp hq h,
    ENNReal.tsum_prod']
  simp only [jointLaw, correctedTerm_mul,
    ENNReal.ofReal_mul (correctedTerm_nonneg (hp.1 _) (hq.1 _) (h _)),
    ENNReal.tsum_mul_left, (hK _).2, mul_one]

theorem relativeEntropy_applyKernel_le [Countable α] [Countable β]
    (K : α → β → ℝ) {p q : α → ℝ}
    (hK : ∀ a, IsProbabilityVector (K a)) (hp : IsProbabilityVector p)
    (hq : IsProbabilityVector q) :
    relativeEntropy (applyKernel K p) (applyKernel K q) ≤ relativeEntropy p q := by
  classical
  by_cases h : Covers p q
  · rw [← merge_jointLaw K p, ← merge_jointLaw K q, ← relativeEntropy_jointLaw K hK hp hq h]
    exact relativeEntropy_mergeLetters_le _ (jointLaw_isProbabilityVector K hK hp)
      (jointLaw_isProbabilityVector K hK hq)
  · simp [relativeEntropy, ApEntropyDefsSpec.relativeEntropy, h]

end OrdinaryV89
