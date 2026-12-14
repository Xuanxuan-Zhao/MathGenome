import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Decrement
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Info
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.GoodScales

open scoped BigOperators
open Finset

namespace LocalUniformity.Decrement

open LawsSpec InfoSpec DecrementSpec

noncomputable section
open Classical

variable {X Y Z T : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype T]

private theorem law (μ : Family) (hp : probability μ) (hn : normalized μ)
    (S : Finset ℕ) (P : Finset Prime) : IsLaw (μ S P) := ⟨hp S P, hn S P⟩

private theorem relabel_law (p : Y → ℝ) (e : X ≃ Y) (hp : IsLaw p) :
    IsLaw (p ∘ e) :=
  ⟨fun x => hp.1 (e x), (e.sum_comp p).trans hp.2⟩

private theorem relabel_entropy (p : Y → ℝ) (e : X ≃ Y) :
    entropy (p ∘ e) = entropy p := by
  unfold entropy
  congr 1
  exact e.sum_comp (fun y => p y * Real.log (p y))

private theorem relabel_conditional (p : Y × T → ℝ) (e : X ≃ Y) (f : Z ≃ T)
    (hp : IsLaw p) :
    conditionalEntropy (p ∘ (e.prodCongr f)) = conditionalEntropy p := by
  have hm : rightMarginal (p ∘ (e.prodCongr f)) = rightMarginal p ∘ f := by
    funext z
    exact e.sum_comp (fun y => p (y, f z))
  have h₁ := Info.chain_rule _ (relabel_law p (e.prodCongr f) hp)
  have h₂ := Info.chain_rule p hp
  rw [relabel_entropy, hm, relabel_entropy] at h₁
  linarith

private theorem sum_fibre [DecidableEq X] (e : X × Y ≃ Z) (p : Z → ℝ) (f : Z → X)
    (hf : ∀ x y, f (e (x, y)) = x) (a : X) :
    (∑ z, if f z = a then p z else 0) = ∑ y, p (e (a, y)) := by
  rw [← e.sum_comp (fun z => if f z = a then p z else 0), Fintype.sum_prod_type]
  simp only [hf, sum_ite_irrel, sum_const_zero]
  simp

private abbrev Signs (S : Finset ℕ) := S → Bool
private abbrev Residues (P : Finset Prime) := (p : P) → ZMod p.val.val
private abbrev residuesType (p : Prime) := ZMod p.val

private theorem word_split {S T : Finset ℕ} (h : Disjoint S T) (μ : Family)
    (hc : consistent μ) (P : Finset Prime) :
    let q : (Signs S × Signs T) × Residues P → ℝ :=
      μ (S ∪ T) P ∘ ((Equiv.piFinsetUnion (fun _ => Bool) h).prodCongr (Equiv.refl _))
    leftConditioning q = μ S P ∧ rightConditioning q = μ T P := by
  let e := Equiv.piFinsetUnion (fun (_ : ℕ) => Bool) h
  constructor
  · funext a
    rw [← hc (T := S ∪ T) (Q := P) subset_union_left (fun _ h => h) a]
    exact (sum_fibre
      (((Equiv.prodAssoc (Signs S) (Residues P) (Signs T)).trans
        ((Equiv.refl _).prodCongr (Equiv.prodComm _ _))).trans
        ((Equiv.prodAssoc (Signs S) (Signs T) (Residues P)).symm.trans
          (e.prodCongr (Equiv.refl _))))
      (μ (S ∪ T) P) (restrict subset_union_left (fun _ h => h))
      (fun x y => Prod.ext (funext fun i => Equiv.piFinsetUnion_left _ h i.prop _) rfl)
      a).symm
  · funext a
    rw [← hc (T := S ∪ T) (Q := P) subset_union_right (fun _ h => h) a]
    exact (sum_fibre
      ((Equiv.prodComm (Signs T × Residues P) (Signs S)).trans
        ((Equiv.prodAssoc (Signs S) (Signs T) (Residues P)).symm.trans
          (e.prodCongr (Equiv.refl _))))
      (μ (S ∪ T) P) (restrict subset_union_right (fun _ h => h))
      (fun x y => Prod.ext (funext fun i => Equiv.piFinsetUnion_right _ h i.prop _) rfl)
      a).symm

private theorem word_subadditive {S T : Finset ℕ} (h : Disjoint S T) (μ : Family)
    (hp : probability μ) (hn : normalized μ) (hc : consistent μ) (P : Finset Prime) :
    wordEntropy μ (S ∪ T) P ≤ wordEntropy μ S P + wordEntropy μ T P := by
  let e := Equiv.piFinsetUnion (fun (_ : ℕ) => Bool) h
  let q := μ (S ∪ T) P ∘ (e.prodCongr (Equiv.refl _))
  have hm : leftConditioning q = μ S P ∧ rightConditioning q = μ T P :=
    word_split h μ hc P
  have hs := Info.conditional_subadditive q (relabel_law _ _ (law μ hp hn _ _))
  rw [hm.1, hm.2, relabel_conditional _ _ _ (law μ hp hn _ _)] at hs
  exact hs

private theorem residue_split {P Q : Finset Prime} (h : Disjoint P Q) (μ : Family)
    (hc : consistent μ) (S : Finset ℕ) :
    let e := Equiv.piFinsetUnion residuesType h
    let q : (Residues P × Residues Q) × Signs S → ℝ :=
      fun a => μ S (P ∪ Q) (a.2, e a.1)
    leftConditioning q = swap (μ S P) ∧ rightConditioning q = swap (μ S Q) := by
  let e := Equiv.piFinsetUnion residuesType h
  constructor
  · funext a
    change (∑ y : Residues Q, μ S (P ∪ Q) (a.2, e (a.1, y))) = μ S P (a.2, a.1)
    rw [← hc (T := S) (Q := P ∪ Q) (fun _ h => h) subset_union_left (a.2, a.1)]
    exact (sum_fibre
      ((Equiv.prodAssoc (Signs S) (Residues P) (Residues Q)).trans
        ((Equiv.refl _).prodCongr e))
      (μ S (P ∪ Q)) (restrict (fun _ h => h) subset_union_left)
      (fun _ _ => Prod.ext rfl (funext fun i => Equiv.piFinsetUnion_left _ h i.prop _))
      (a.2, a.1)).symm
  · funext a
    change (∑ y : Residues P, μ S (P ∪ Q) (a.2, e (y, a.1))) = μ S Q (a.2, a.1)
    rw [← hc (T := S) (Q := P ∪ Q) (fun _ h => h) subset_union_right (a.2, a.1)]
    exact (sum_fibre
      ((Equiv.prodAssoc (Signs S) (Residues Q) (Residues P)).trans
        ((Equiv.refl _).prodCongr ((Equiv.prodComm _ _).trans e)))
      (μ S (P ∪ Q)) (restrict (fun _ h => h) subset_union_right)
      (fun _ _ => Prod.ext rfl (funext fun i => Equiv.piFinsetUnion_right _ h i.prop _))
      (a.2, a.1)).symm

private theorem residue_subadditive {P Q : Finset Prime} (h : Disjoint P Q) (μ : Family)
    (hp : probability μ) (hn : normalized μ) (hc : consistent μ) (S : Finset ℕ) :
    conditionalEntropy (swap (μ S (P ∪ Q))) ≤
      conditionalEntropy (swap (μ S P)) + conditionalEntropy (swap (μ S Q)) := by
  let e := Equiv.piFinsetUnion residuesType h
  let q : (Residues P × Residues Q) × Signs S → ℝ :=
    swap (μ S (P ∪ Q)) ∘ (e.prodCongr (Equiv.refl _))
  have hm : leftConditioning q = swap (μ S P) ∧ rightConditioning q = swap (μ S Q) :=
    residue_split h μ hc S
  have hs : IsLaw (swap (μ S (P ∪ Q))) :=
    relabel_law (μ S (P ∪ Q)) (Equiv.prodComm _ _) (law μ hp hn _ _)
  have hd := Info.conditional_subadditive q (relabel_law _ _ hs)
  rw [hm.1, hm.2, show conditionalEntropy q = _ from relabel_conditional _ e (Equiv.refl _) hs] at hd
  exact hd

/-- The information gained upon adjoining a disjoint block of residues. -/
theorem word_conditional_information {P Q : Finset Prime} (hd : Disjoint P Q)
    (μ : Family) (hp : probability μ) (hn : normalized μ) (hc : consistent μ)
    (S : Finset ℕ) :
    let e := Equiv.piFinsetUnion (fun p : Prime => ZMod p.val) hd
    let q : ((S → Bool) × ((p : Q) → ZMod p.val.val)) ×
        ((p : P) → ZMod p.val.val) → ℝ :=
      fun a => μ S (P ∪ Q) (a.1.1, e (a.2, a.1.2))
    conditionalMutualInformation q = wordEntropy μ S P - wordEntropy μ S (P ∪ Q) ∧
    0 ≤ conditionalMutualInformation q := by
  let e := Equiv.piFinsetUnion residuesType hd
  let q : (Signs S × Residues Q) × Residues P → ℝ :=
    fun a => μ S (P ∪ Q) (a.1.1, e (a.2, a.1.2))
  let eqv := (Equiv.prodAssoc (Signs S) (Residues Q) (Residues P)).trans
    ((Equiv.refl _).prodCongr ((Equiv.prodComm _ _).trans e))
  have hl : IsLaw q := relabel_law _ eqv (law μ hp hn _ _)
  have hm : leftConditioning q = μ S P := by
    funext a
    exact congrFun (residue_split hd μ hc S).1 a.swap
  have he : conditionalEntropy (reassociate q) = wordEntropy μ S (P ∪ Q) :=
    relabel_conditional (μ S (P ∪ Q)) (Equiv.refl _) ((Equiv.prodComm _ _).trans e)
      (law μ hp hn _ _)
  refine ⟨?_, Info.conditional_nonneg q hl⟩
  change conditionalEntropy (leftConditioning q) - conditionalEntropy (reassociate q) = _
  rw [hm, he]
  rfl

private theorem word_shift {A : ℕ} (μ : Family) (hp : probability μ) (hn : normalized μ)
    (hi : shiftInvariant A μ) (j : ℕ) (S : Finset ℕ) (P : Finset Prime) :
    wordEntropy μ (S.map (addOffset (A * j))) P = wordEntropy μ S P := by
  let e : Signs S ≃ Signs (S.map (addOffset (A * j))) :=
    Equiv.piCongrLeft (fun _ => Bool) (Finset.equivMap (addOffset (A * j)) S)
  let f : Residues P ≃ Residues P :=
    Equiv.piCongrRight (fun p => Equiv.subRight (j : ZMod p.val.val))
  have he : μ (S.map (addOffset (A * j))) P ∘ (e.prodCongr f) = μ S P :=
    by
      funext a
      have ha : (e.prodCongr f) a = shiftPattern A j a := by
        apply Prod.ext
        · funext i
          simp [e, shiftPattern, Equiv.piCongrLeft_apply]
        · funext p
          simp [f, shiftPattern]
      simpa only [Function.comp_apply, ha] using hi j S P a
  exact (relabel_conditional _ e f (law μ hp hn _ _)).symm.trans (congrArg conditionalEntropy he)

theorem mem_band {t : ℕ} {p : Prime} :
    p ∈ band t ↔ 2 ^ t < p.val ∧ p.val ≤ 2 ^ (t + 1) := by
  simp only [band, mem_map, mem_attach, true_and, pow_succ]
  constructor
  · rintro ⟨q, rfl⟩
    have h := mem_Ioc.mp (mem_filter.mp q.prop).1
    change (2 : ℕ) ^ t < q.val ∧ q.val ≤ 2 ^ t * 2
    omega
  · intro h
    have hmem : p.val ∈ primeBand (2 ^ t) :=
      mem_filter.mpr ⟨mem_Ioc.mpr (by omega), p.prop⟩
    exact ⟨⟨p.val, hmem⟩, rfl⟩

theorem band_card (t : ℕ) : (band t).card = primeBandCount (2 ^ t) := by
  rw [band, card_map, card_attach]
  rfl

private theorem earlier_succ (t : ℕ) (ht : 1 ≤ t) :
    earlier (t + 1) = earlier t ∪ band t := by
  ext p
  simp only [earlier, mem_biUnion, mem_Ico, mem_union]
  constructor
  · rintro ⟨i, ⟨hi, hit⟩, hp⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hit) with h | rfl
    · exact Or.inl ⟨i, ⟨hi, h⟩, hp⟩
    · exact Or.inr hp
  · rintro (⟨i, ⟨hi, hit⟩, hp⟩ | hp)
    · exact ⟨i, ⟨hi, by omega⟩, hp⟩
    · exact ⟨t, ⟨ht, by omega⟩, hp⟩

private theorem earlier_disjoint (t : ℕ) : Disjoint (earlier t) (band t) := by
  rw [Finset.disjoint_left]
  intro p hp hpt
  obtain ⟨i, hi, hpi⟩ := mem_biUnion.mp hp
  have h := (mem_Ico.mp hi).2
  have hpow : (2 : ℕ) ^ (i + 1) ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) (by omega)
  exact (not_lt_of_ge ((mem_band.mp hpi).2.trans hpow)) (mem_band.mp hpt).1

private theorem sign_marginal (μ : Family) (hc : consistent μ) (S : Finset ℕ)
    (P : Finset Prime) :
    leftMarginal (μ S P) = leftMarginal (μ S ∅) := by
  let b : Residues ∅ := fun i => isEmptyElim i
  funext a
  have hh := hc (T := S) (Q := P) (fun _ h => h) (empty_subset P) (a, b)
  have he (z : Pattern S P) : restrict (fun _ h => h) (empty_subset P) z = (a, b) ↔
      z.1 = a := by
    constructor
    · exact congrArg Prod.fst
    · exact fun h => Prod.ext h (Subsingleton.elim _ _)
  simp_rw [he] at hh
  rw [sum_fibre (Equiv.refl (Signs S × Residues P)) _ Prod.fst (fun _ _ => rfl)] at hh
  unfold leftMarginal
  rw [Fintype.sum_eq_single b (fun y hy => (hy (Subsingleton.elim _ _)).elim)]
  exact hh

private theorem residue_marginal (μ : Family) (hc : consistent μ) (hu : uniformResidues μ)
    (S : Finset ℕ) (P : Finset Prime) (b : Residues P) :
    rightMarginal (μ S P) b = ∏ p : P, (p.val.val : ℝ)⁻¹ := by
  let a : Signs ∅ := fun i => isEmptyElim i
  have hh := hc (T := S) (Q := P) (empty_subset S) (fun _ h => h) (a, b)
  have he (z : Pattern S P) : restrict (empty_subset S) (fun _ h => h) z = (a, b) ↔
      z.2 = b := by
    constructor
    · exact congrArg Prod.snd
    · exact fun h => Prod.ext (Subsingleton.elim _ _) h
  simp_rw [he] at hh
  rw [sum_fibre (Equiv.prodComm (Residues P) (Signs S)) _ Prod.snd (fun _ _ => rfl)] at hh
  exact hh.trans (hu P (a, b))

private theorem residue_entropy (μ : Family) (hp : probability μ) (hn : normalized μ)
    (hc : consistent μ) (hu : uniformResidues μ) (S : Finset ℕ) (P : Finset Prime) :
    entropy (rightMarginal (μ S P)) = ∑ p ∈ P, Real.log (p.val : ℝ) := by
  let w := ∏ p : P, (p.val.val : ℝ)⁻¹
  have he : ∀ b, rightMarginal (μ S P) b = w := residue_marginal μ hc hu S P
  have hm := (Info.right_marginal_isLaw (law μ hp hn S P)).2
  unfold entropy
  simp_rw [he, ← sum_mul] at *
  rw [hm, one_mul]
  unfold w
  rw [Real.log_prod]
  · simp only [Real.log_inv, sum_neg_distrib, neg_neg]
    exact (sum_attach P (fun p : Prime => Real.log (p.val : ℝ)))
  · intro p _
    exact inv_ne_zero (by exact_mod_cast p.val.prop.ne_zero)

private theorem entropy_balance (p : X × Y → ℝ) (hp : IsLaw p) :
    conditionalEntropy p =
      entropy (leftMarginal p) - entropy (rightMarginal p) + conditionalEntropy (swap p) := by
  have h₁ := Info.chain_rule p hp
  have h₂ := Info.chain_rule (swap p) (relabel_law _ (Equiv.prodComm _ _) hp)
  have he : entropy (swap p) = entropy p := relabel_entropy _ (Equiv.prodComm _ _)
  rw [he] at h₂
  change entropy p = entropy (leftMarginal p) + conditionalEntropy (swap p) at h₂
  linarith

private theorem residue_conditional_sum (μ : Family) (hp : probability μ) (hn : normalized μ)
    (hc : consistent μ) (S : Finset ℕ) (P : Finset Prime) :
    conditionalEntropy (swap (μ S P)) ≤ ∑ p ∈ P, conditionalEntropy (swap (μ S {p})) := by
  induction P using Finset.induction_on with
  | empty =>
    have he : ∀ a, given (swap (μ S ∅)) a =
        fun _ => if leftMarginal (μ S ∅) a = 0 then 0 else 1 := by
      intro a
      funext b
      have hm : leftMarginal (μ S ∅) a = μ S ∅ (a, b) := by
        unfold leftMarginal
        rw [Fintype.sum_eq_single b (fun y hy => (hy (Subsingleton.elim _ _)).elim)]
      change μ S ∅ (a, b) / leftMarginal (μ S ∅) a = _
      rw [← hm]
      by_cases hz : leftMarginal (μ S ∅) a = 0 <;> simp [hz]
    unfold conditionalEntropy
    simp only [he, entropy, sum_empty]
    simp [apply_ite Real.log]
  | @insert p P h ih =>
    have hd : Disjoint ({p} : Finset Prime) P := disjoint_singleton_left.mpr h
    rw [sum_insert h, ← singleton_union]
    exact (residue_subadditive hd μ hp hn hc S).trans (add_le_add_right ih _)

private theorem information_bound (μ : Family) (hp : probability μ) (hn : normalized μ)
    (hc : consistent μ) (hu : uniformResidues μ) (S : Finset ℕ)
    {P Q : Finset Prime} (hd : Disjoint P Q) :
    (∑ p ∈ Q, mutualInformation (μ S {p})) ≤
      wordEntropy μ S P - wordEntropy μ S (P ∪ Q) := by
  have h1 := entropy_balance (μ S P) (law μ hp hn S P)
  have h2 := entropy_balance (μ S (P ∪ Q)) (law μ hp hn S (P ∪ Q))
  rw [sign_marginal μ hc S P, residue_entropy μ hp hn hc hu] at h1
  rw [sign_marginal μ hc, residue_entropy μ hp hn hc hu, sum_union hd] at h2
  have h3 := residue_subadditive hd μ hp hn hc S
  have h4 := residue_conditional_sum μ hp hn hc S Q
  have h5 : (∑ p ∈ Q, mutualInformation (μ S {p})) =
      (∑ p ∈ Q, Real.log (p.val : ℝ)) -
        ∑ p ∈ Q, conditionalEntropy (swap (μ S {p})) := by
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro p _
    unfold mutualInformation
    rw [entropy_balance _ (law μ hp hn S {p}), residue_entropy μ hp hn hc hu, sum_singleton]
    ring
  unfold wordEntropy
  linarith

private theorem word_entropy_le (μ : Family) (hp : probability μ) (hn : normalized μ)
    (S : Finset ℕ) (P : Finset Prime) :
    wordEntropy μ S P ≤ (S.card : ℝ) * Real.log 2 := by
  have hl := Info.left_marginal_isLaw (law μ hp hn S P)
  have he := Info.entropy_range _ hl
  have hcard : Fintype.card (Signs S) = 2 ^ S.card := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
  have hcount : ((univ.filter fun a => 0 < leftMarginal (μ S P) a).card : ℝ) ≤
      (2 : ℝ) ^ S.card := by
    exact_mod_cast (Finset.card_filter_le _ _).trans_eq hcard
  have hs : 0 < (univ.filter fun a => 0 < leftMarginal (μ S P) a).card := by
    apply Finset.Nonempty.card_pos
    by_contra! he
    have hz (a : Signs S) : leftMarginal (μ S P) a = 0 := by
      exact le_antisymm (le_of_not_gt (fun h => by
        have hm : a ∈ univ.filter (fun a => 0 < leftMarginal (μ S P) a) :=
          mem_filter.mpr ⟨mem_univ a, h⟩
        simp only [he, notMem_empty] at hm)) (hl.1 a)
    simpa [hz] using hl.2
  have hm := Real.log_le_log (by exact_mod_cast hs) hcount
  rw [Real.log_pow] at hm
  exact (Info.entropy_conditioning_decreases (law μ hp hn S P)).trans (he.trans hm)

private theorem word_double {A C : ℕ} (hA : A ∣ C) (μ : Family)
    (hp : probability μ) (hn : normalized μ) (hc : consistent μ)
    (hi : shiftInvariant A μ) (t : ℕ) (P : Finset Prime) :
    wordEntropy μ (wordOffsets C (t + 1)) P ≤ 2 * wordEntropy μ (wordOffsets C t) P := by
  let L := primeWordLength C (2 ^ t)
  let S := wordOffsets C t
  have hL : A ∣ L := dvd_mul_of_dvd_left hA _
  obtain ⟨j, hj⟩ := hL
  have hd : Disjoint S (S.map (addOffset (A * j))) := by
    rw [Finset.disjoint_left]
    intro n hn' hm
    obtain ⟨m, hms, he⟩ := mem_map.mp hm
    change m + A * j = n at he
    have hnL : n < L := mem_range.mp hn'
    omega
  have he : wordOffsets C (t + 1) = S ∪ S.map (addOffset (A * j)) := by
    have hlen : primeWordLength C (2 ^ (t + 1)) = L + L := by
      simp [primeWordLength, L, pow_succ, Nat.mul_add, Nat.mul_two]
    ext n
    change n ∈ range (primeWordLength C (2 ^ (t + 1))) ↔ n ∈ S ∪ S.map _
    rw [hlen, mem_range, mem_union, mem_map]
    constructor
    · intro hh
      by_cases h : n < L
      · exact Or.inl (mem_range.mpr h)
      · exact Or.inr ⟨n - L, mem_range.mpr (by omega),
          show n - L + A * j = n by omega⟩
    · rintro (h | ⟨m, hm, he⟩)
      · have hh : n < L := mem_range.mp h
        omega
      · have hh : m < L := mem_range.mp hm
        change m + A * j = n at he
        omega
  rw [he]
  have hs := word_subadditive hd μ hp hn hc P
  rw [word_shift μ hp hn hi] at hs
  linarith

theorem entropy_decrement : decrementStatement := by
  intro A C μ _ hC hd hp hn hc hi hu
  let h := normalizedEntropy μ C
  let I := informationCost μ C
  let L := fun t : ℕ => (primeWordLength C (2 ^ t) : ℝ)
  have hL (t : ℕ) : L t = (C : ℝ) * (2 : ℝ) ^ t := by simp [L, primeWordLength]
  have hLp (t : ℕ) : 0 < L t := by rw [hL]; positivity
  have hLs (t : ℕ) : L (t + 1) = 2 * L t := by
    rw [hL, hL, pow_succ]
    ring
  have hnonneg (t : ℕ) : 0 ≤ h t := by
    exact div_nonneg (Info.conditional_entropy_nonneg (law μ hp hn _ _)) (hLp t).le
  have hI (t : ℕ) (ht : 1 ≤ t) : 0 ≤ I t := by
    unfold I informationCost
    rw [earlier_succ t ht]
    obtain ⟨he, hnonneg⟩ := word_conditional_information (earlier_disjoint t) μ hp hn hc
      (wordOffsets C t)
    exact he ▸ hnonneg
  have hstep (t : ℕ) : h (t + 1) ≤ h t - I t / L t := by
    have hs := word_double hd μ hp hn hc hi t (earlier (t + 1))
    change _ / L (t + 1) ≤ _ / L t - (_ - _) / L t
    rw [← sub_div, sub_sub_cancel, hLs]
    apply (div_le_div_iff₀ (mul_pos (by norm_num) (hLp t)) (hLp t)).2
    exact mul_le_mul_of_nonneg_right hs (hLp t).le |>.trans_eq (by ring)
  have hinit : h 1 ≤ Real.log 2 := by
    apply (div_le_iff₀ (hLp 1)).2
    rw [mul_comm]
    simpa only [wordOffsets, card_range] using
      word_entropy_le μ hp hn (wordOffsets C 1) (earlier 1)
  have hterm (t : ℕ) : I t / (2 : ℝ) ^ t = (C : ℝ) * (I t / L t) := by
    rw [hL]
    field_simp
  have htel (n : ℕ) :
      (∑ t ∈ range n, I (t + 1) / (2 : ℝ) ^ (t + 1)) ≤ (C : ℝ) * (h 1 - h (n + 1)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, hterm]
      have hs := mul_le_mul_of_nonneg_left (hstep (n + 1)) (show 0 ≤ (C : ℝ) by positivity)
      linarith
  have hb (n : ℕ) :
      (∑ t ∈ range n, I (t + 1) / (2 : ℝ) ^ (t + 1)) ≤ (C : ℝ) * Real.log 2 :=
    (htel n).trans (mul_le_mul_of_nonneg_left (by linarith [hnonneg (n + 1)]) (by positivity))
  have hf (n : ℕ) : 0 ≤ I (n + 1) / (2 : ℝ) ^ (n + 1) :=
    div_nonneg (hI _ (by omega)) (by positivity)
  have hs := summable_of_sum_range_le hf hb
  refine ⟨?_, hs, Real.tsum_le_of_sum_range_le hf hb, GoodScales.selectAdmissibleScales I hI hs⟩
  intro t ht
  refine ⟨hnonneg _, hstep _, ?_⟩
  unfold primeInformation informationCost
  rw [earlier_succ t ht]
  exact information_bound μ hp hn hc hu _ (earlier_disjoint t)

end
end LocalUniformity.Decrement
