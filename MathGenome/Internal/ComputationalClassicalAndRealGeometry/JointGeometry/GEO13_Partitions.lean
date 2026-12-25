import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Admissible
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Partitions
import Mathlib.Data.Finsupp.Multiset

namespace JointGeometry.GEO13

open scoped BigOperators
open PowerSeries

private theorem admissible_nil : isAdmissible [] := by
  constructor
  · simp
  · intro k
    simp [Specs.JointGeometry.GEO13.paddedEntry]

private theorem admissible_cons {x : ℕ} {xs : List ℕ} (hx : 0 < x)
    (hxs : isAdmissible xs) (h : 2 * paddedEntry xs 0 ≤ x) :
    isAdmissible (x :: xs) := by
  constructor
  · intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hx
    · exact hxs.1 _ hy
  · intro k
    cases k with
    | zero => exact h
    | succ k => exact hxs.2 k

private theorem paddedEntry_ext {xs ys : List ℕ}
    (hx : ∀ x ∈ xs, 0 < x) (hy : ∀ y ∈ ys, 0 < y)
    (h : ∀ k, paddedEntry xs k = paddedEntry ys k) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      have h0 : 0 = y := h 0
      exact ((hy y (by simp)).ne' h0.symm).elim
  | cons x xs ih =>
    cases ys with
    | nil =>
      have h0 : x = 0 := h 0
      exact ((hx x (by simp)).ne' h0).elim
    | cons y ys =>
      have h0 : x = y := h 0
      have ht := ih (ys := ys)
        (fun z hz => hx z (List.mem_cons_of_mem _ hz))
        (fun z hz => hy z (List.mem_cons_of_mem _ hz)) (fun k => h (k + 1))
      rw [h0, ht]

private theorem paddedEntry_recurrence (i : AdmissibleSequence) (k : ℕ) :
    paddedEntry i.val k = differences i k + 2 * paddedEntry i.val (k + 1) := by
  rw [differences_apply, Nat.sub_add_cancel (i.property.2 k)]

private theorem exists_admissible_of_differences (n : ℕ) (a : ℕ → ℕ)
    (ha : ∀ k, n ≤ k → a k = 0) :
    ∃ i : AdmissibleSequence, ∀ k, differences i k = a k := by
  induction n generalizing a with
  | zero =>
    refine ⟨⟨[], admissible_nil⟩, fun k => ?_⟩
    simp [ha k (Nat.zero_le k)]
  | succ n ih =>
    obtain ⟨i, hi⟩ := ih (fun k => a (k + 1)) (fun k hk => ha (k + 1) (by omega))
    let x := a 0 + 2 * paddedEntry i.val 0
    by_cases hx : x = 0
    · have hhead : paddedEntry i.val 0 = 0 := by dsimp [x] at hx; omega
      have hi0 : i.val = [] := by
        cases h : i.val with
        | nil => rfl
        | cons y ys =>
          have hp := i.property.1 y (by rw [h]; simp)
          rw [h] at hhead
          change y = 0 at hhead
          omega
      have hall (k : ℕ) : a k = 0 := by
        cases k with
        | zero => dsimp [x] at hx; omega
        | succ k =>
          specialize hi k
          rw [differences_apply, hi0] at hi
          simpa [Specs.JointGeometry.GEO13.paddedEntry] using hi.symm
      exact ih a (fun k _ => hall k)
    · let j : AdmissibleSequence :=
        ⟨x :: i.val, admissible_cons (Nat.pos_of_ne_zero hx) i.property (by dsimp [x]; omega)⟩
      refine ⟨j, fun k => ?_⟩
      cases k with
      | zero =>
        rw [differences_apply]
        change x - 2 * paddedEntry i.val 0 = a 0
        dsimp [x]
        omega
      | succ k =>
        rw [differences_apply]
        exact (differences_apply i k).symm.trans (hi k)

theorem differences_bijective : Function.Bijective differences := by
  classical
  constructor
  · intro i j hij
    have heq (n : ℕ) : ∀ k, max i.val.length j.val.length ≤ k + n →
        paddedEntry i.val k = paddedEntry j.val k := by
      induction n with
      | zero =>
        intro k hk
        rw [paddedEntry_eq_zero (by omega : i.val.length ≤ k),
          paddedEntry_eq_zero (by omega : j.val.length ≤ k)]
      | succ n ih =>
        intro k hk
        rw [paddedEntry_recurrence i k, paddedEntry_recurrence j k, hij,
          ih (k + 1) (by omega)]
    exact Subtype.ext
      (paddedEntry_ext i.property.1 j.property.1 (fun k => heq (max i.val.length j.val.length) k (by omega)))
  · intro a
    let n := a.support.sup id + 1
    obtain ⟨i, hi⟩ := exists_admissible_of_differences n a (by
      intro k hk
      by_contra hz
      have hle : k ≤ a.support.sup id := Finset.le_sup (f := id) (Finsupp.mem_support_iff.mpr hz)
      dsimp [n] at hk
      omega)
    exact ⟨i, Finsupp.ext hi⟩

private theorem sum_paddedEntry (xs : List ℕ) :
    ∑ k ∈ Finset.range xs.length, paddedEntry xs k = xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    change (∑ k ∈ Finset.range xs.length, paddedEntry xs k) + x = x + xs.sum
    rw [ih, Nat.add_comm]

private theorem sum_differences_range (i : AdmissibleSequence) (w : ℕ → ℕ) :
    (differences i).sum (fun k a => w k * a) =
      ∑ k ∈ Finset.range i.val.length, w k * differences i k := by
  apply Finsupp.sum_of_support_subset
  · intro k hk
    rw [Finset.mem_range]
    by_contra! h
    exact (Finsupp.mem_support_iff.mp hk) (by simp [paddedEntry_eq_zero h])
  · simp

private theorem sum_shift (p : ℕ → ℕ) (n : ℕ) (hn : p n = 0) :
    (∑ k ∈ Finset.range n, p k) = (∑ k ∈ Finset.range n, p (k + 1)) + p 0 := by
  have h := Finset.sum_range_succ' (f := p) n
  rw [Finset.sum_range_succ, hn, add_zero] at h
  exact h

private theorem sum_weighted_recurrence (i : AdmissibleSequence) (w : ℕ → ℕ) :
    (∑ k ∈ Finset.range i.val.length, w k * paddedEntry i.val k) =
      (∑ k ∈ Finset.range i.val.length, w k * differences i k) +
      ∑ k ∈ Finset.range i.val.length, w k * (2 * paddedEntry i.val (k + 1)) := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [← Nat.mul_add, ← paddedEntry_recurrence]

theorem excess_eq_sum_differences (i : AdmissibleSequence) :
    excess i = (differences i).sum (fun _ a => a) := by
  have h := sum_weighted_recurrence i (fun _ => 1)
  simp only [Nat.one_mul, ← Finset.mul_sum] at h
  have htail : (∑ k ∈ Finset.range i.val.length, paddedEntry i.val (k + 1)) =
      i.val.tail.sum := by
    cases h : i.val with
    | nil => simp
    | cons x xs =>
      rw [List.length_cons, Finset.sum_range_succ,
        paddedEntry_eq_zero (i := x :: xs) (by simp), add_zero]
      exact sum_paddedEntry xs
  rw [sum_shift (paddedEntry i.val) _ (paddedEntry_eq_zero le_rfl), htail] at h
  have hs := sum_differences_range i (fun _ => 1)
  simp only [Nat.one_mul] at hs
  rw [hs]
  change paddedEntry i.val 0 - i.val.tail.sum = _
  omega

private theorem steenrodPart_succ (k : ℕ) :
    steenrodPart (k + 1) = 2 * steenrodPart k + 1 := by
  have h : 0 < (2 : ℕ) ^ (k + 1) := by positivity
  unfold steenrodPart Specs.JointGeometry.GEO13.steenrodPart
  rw [pow_succ (2 : ℕ) (k + 1)]
  omega

theorem weight_eq_weighted_differences (i : AdmissibleSequence) :
    weight i = (differences i).sum (fun k a => steenrodPart k * a) := by
  rw [sum_differences_range]
  have h := sum_weighted_recurrence i steenrodPart
  rw [sum_shift (fun k => steenrodPart k * paddedEntry i.val k) _
    (by simp)] at h
  simp only [steenrodPart_succ, Nat.add_mul, Nat.one_mul, Finset.sum_add_distrib] at h
  have hs : (∑ k ∈ Finset.range i.val.length,
      2 * steenrodPart k * paddedEntry i.val (k + 1)) =
      ∑ k ∈ Finset.range i.val.length, steenrodPart k * (2 * paddedEntry i.val (k + 1)) := by
    apply Finset.sum_congr rfl
    intro k _
    ac_rfl
  rw [hs] at h
  have hzero : steenrodPart 0 = 1 := rfl
  rw [hzero, Nat.one_mul] at h
  have hw := (sum_shift (paddedEntry i.val) _ (paddedEntry_eq_zero le_rfl))
  rw [sum_paddedEntry] at hw
  change i.val.sum = _
  omega

theorem hilbertProduct_union (A B : Set ℕ) (h : Disjoint A B) :
    hilbertProduct (A ∪ B) = hilbertProduct A * hilbertProduct B := by
  classical
  apply PowerSeries.ext
  intro d
  have sameCoeffs :
      coeff d (hilbertProduct A * hilbertProduct B) =
        coeff d (hilbertPartialProduct A d * hilbertPartialProduct B d) := by
    rw [coeff_mul, coeff_mul]
    apply Finset.sum_congr rfl
    intro ij hij
    have hs := Finset.mem_antidiagonal.mp hij
    rw [coeff_hilbertProduct A ij.1 d (by omega), coeff_hilbertProduct B ij.2 d (by omega)]
  rw [sameCoeffs, coeff_hilbertProduct _ d d le_rfl]
  unfold hilbertPartialProduct Specs.JointGeometry.GEO13.hilbertPartialProduct
  rw [← Finset.prod_union]
  · congr 2
    ext k
    simp only [Finset.mem_union, Finset.mem_filter, Set.mem_union]
    tauto
  · rw [Finset.disjoint_left]
    intro k hkA hkB
    exact Set.disjoint_left.mp h (Finset.mem_filter.mp hkA).2 (Finset.mem_filter.mp hkB).2

theorem hilbertProduct_cancel (A B : Set ℕ) (h : Disjoint A B) (q : PowerSeries ℤ) :
    hilbertProduct (A ∪ B) = hilbertProduct A * q ↔ q = hilbertProduct B := by
  have hu : IsUnit (hilbertProduct A) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [constantCoeff_hilbertProduct]; exact isUnit_one)
  rw [hilbertProduct_union A B h, hu.mul_right_inj, eq_comm]

theorem hilbertProduct_bordism_cancel (q : PowerSeries ℤ) :
    hilbertProduct Set.univ = hilbertProduct steenrodParts * q ↔
      q = hilbertProduct bordismParts := by
  have hdisj : Disjoint steenrodParts bordismParts := by
    rw [Set.disjoint_left]
    exact fun _ hs hb => hb.2 hs
  have hoff : hilbertProduct Set.univ = hilbertProduct (steenrodParts ∪ bordismParts) := by
    classical
    apply PowerSeries.ext
    intro d
    rw [coeff_hilbertProduct _ d d le_rfl, coeff_hilbertProduct _ d d le_rfl]
    unfold hilbertPartialProduct Specs.JointGeometry.GEO13.hilbertPartialProduct
    congr 2
    ext k
    simp only [Finset.mem_filter, Set.mem_univ, and_true]
    refine ⟨fun hk => ?_, And.left⟩
    refine ⟨hk, ?_⟩
    by_cases hs : k ∈ steenrodParts
    · exact Or.inl hs
    · exact Or.inr ⟨(Finset.mem_Icc.mp hk).1, hs⟩
  rw [hoff, hilbertProduct_cancel _ _ hdisj]

private theorem part_le_degree {d k : ℕ} {p : Partition d} (hk : k ∈ p.parts) : k ≤ d :=
  (Multiset.le_sum_of_mem hk).trans_eq p.parts_sum

private noncomputable def partitionWithPart {A : Set ℕ} {d a : ℕ}
    (ha : a ∈ A) (hpos : 0 < a) (hd : a ≤ d) :
    {p : RestrictedPartition A d // a ∈ p.val.parts} ≃ RestrictedPartition A (d - a) := by
  let e := Nat.Partition.partitionWithPartEquiv hpos hd
  let e₁ : {p : RestrictedPartition A d // a ∈ p.val.parts} ≃
      {p : {p : Partition d // a ∈ p.parts} // ∀ k ∈ p.val.parts, k ∈ A} :=
    { toFun := fun p => ⟨⟨p.val.val, p.property⟩, p.val.property⟩
      invFun := fun p => ⟨⟨p.val.val, p.property⟩, p.val.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine e₁.trans (e.subtypeEquiv fun p => ?_)
  constructor
  · intro hp k hk
    change k ∈ p.val.parts.erase a at hk
    exact hp k (Multiset.mem_of_mem_erase hk)
  · intro hp k hk
    have hm := Multiset.cons_erase p.property
    rw [← hm, Multiset.mem_cons] at hk
    exact hk.elim (fun h => h.symm ▸ ha) (hp k)

private noncomputable def partitionWithoutPart {A : Set ℕ} {a d : ℕ}
    (ha : a ∉ A) :
    {p : RestrictedPartition (insert a A) d // a ∉ p.val.parts} ≃ RestrictedPartition A d where
  toFun p := ⟨p.val.val, fun k hk => (p.val.property k hk).resolve_left
    (fun h => p.property (h ▸ hk))⟩
  invFun p := ⟨⟨p.val, fun k hk => Or.inr (p.property k hk)⟩,
    fun h => ha (p.property a h)⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem card_partition_insert {A : Set ℕ} {a : ℕ} (ha : a ∉ A) (hp : 0 < a) (d : ℕ) :
    Nat.card (RestrictedPartition (insert a A) d) =
      Nat.card (RestrictedPartition A d) +
        if a ≤ d then Nat.card (RestrictedPartition (insert a A) (d - a)) else 0 := by
  classical
  let P := RestrictedPartition (insert a A) d
  let C : P → Prop := fun p => a ∈ p.val.parts
  change Nat.card P = _
  rw [← Nat.card_congr (Equiv.sumCompl C), Nat.card_sum,
    Nat.card_congr (partitionWithoutPart ha), Nat.add_comm]
  split_ifs with hd
  · exact congrArg (_ + ·) (Nat.card_congr (partitionWithPart (Set.mem_insert a A) hp hd))
  · have : IsEmpty {p : P // C p} :=
      ⟨fun p => hd (part_le_degree p.property)⟩
    simp

private theorem coeff_prod_eq_card (S : Finset ℕ) (hpos : ∀ a ∈ S, 0 < a) (d : ℕ) :
    coeff d (∏ a ∈ S, geometricFactor a) = (Nat.card (RestrictedPartition (S : Set ℕ) d) : ℤ) := by
  classical
  induction S using Finset.induction_on generalizing d with
  | empty =>
    rw [Finset.prod_empty, coeff_one]
    split_ifs with hd
    · subst d
      have e : Nat.card (RestrictedPartition (∅ : Set ℕ) 0) = 1 := by
        apply Nat.card_eq_one_iff_exists.mpr
        refine ⟨⟨default, by simp⟩, fun p => Subtype.ext (Subsingleton.elim _ _)⟩
      simp only [Finset.coe_empty, e, Nat.cast_one]
    · have : IsEmpty (RestrictedPartition (∅ : Set ℕ) d) := ⟨fun p => by
        have hparts : p.val.parts = 0 :=
          Multiset.eq_zero_of_forall_notMem (fun k hk => p.property k hk)
        exact hd (by simpa [hparts] using p.val.parts_sum.symm)⟩
      simp
  | @insert a S ha ih =>
    let P : PowerSeries ℤ := ∏ k ∈ insert a S, geometricFactor k
    let Q : PowerSeries ℤ := ∏ k ∈ S, geometricFactor k
    have hp := hpos a (Finset.mem_insert_self _ _)
    have hS : ∀ k ∈ S, 0 < k := fun k hk => hpos k (Finset.mem_insert_of_mem hk)
    have hmul : P * (1 - X ^ a) = Q := by
      dsimp [P, Q]
      rw [Finset.prod_insert ha, mul_comm (geometricFactor a), mul_assoc,
        geometricFactor_mul hp, mul_one]
    clear hpos
    change coeff d P = _
    simp only [Finset.coe_insert]
    have hrec (n : ℕ) : coeff n P - (if a ≤ n then coeff (n - a) P else 0) = coeff n Q := by
      simpa [mul_sub, coeff_mul_X_pow'] using congrArg (coeff n) hmul
    induction d using Nat.strong_induction_on with
    | h d hd =>
      rw [card_partition_insert (A := (S : Set ℕ)) ha hp d, Nat.cast_add]
      have hQ := ih hS d
      change coeff d Q = _ at hQ
      have he := hrec d
      rw [hQ] at he
      by_cases had : a ≤ d
      · rw [ite_eq_left had, hd (d - a) (by omega)] at he
        rw [ite_eq_left had]
        omega
      · simp [had] at he ⊢
        exact he

theorem coeff_hilbertProduct_eq_partition_card (allowed : Set ℕ) (d : ℕ) :
    coeff d (hilbertProduct allowed) = (Nat.card (RestrictedPartition allowed d) : ℤ) := by
  classical
  let S := (Finset.Icc 1 d).filter (· ∈ allowed)
  rw [coeff_hilbertProduct allowed d d le_rfl]
  change coeff d (∏ a ∈ S, geometricFactor a) = _
  rw [coeff_prod_eq_card S (fun a ha => (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1)]
  congr 1
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro p
  constructor
  · exact fun h k hk => (Finset.mem_filter.mp (h k hk)).2
  · exact fun h k hk =>
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨p.parts_pos hk, part_le_degree hk⟩, h k hk⟩

private theorem steenrodPart_pos (k : ℕ) : 0 < steenrodPart k := by
  cases k with
  | zero => decide
  | succ k => rw [steenrodPart_succ]; omega

private theorem steenrodPart_injective : Function.Injective steenrodPart :=
  (strictMono_nat_of_lt_succ fun k => by rw [steenrodPart_succ]; omega).injective

private theorem sum_steenrodParts (a : ℕ →₀ ℕ) :
    (a.toMultiset.map steenrodPart).sum = a.sum (fun k n => steenrodPart k * n) := by
  rw [Finsupp.toMultiset_apply, Finsupp.multiset_map_sum, Finsupp.multiset_sum_sum]
  congr 1
  funext k n
  rw [← Multiset.coe_mapAddMonoidHom, map_nsmul, Multiset.coe_mapAddMonoidHom,
    ← Multiset.coe_sumAddMonoidHom, map_nsmul, Multiset.coe_sumAddMonoidHom]
  simp [Nat.mul_comm]

private theorem exists_multiset_map_of_mem_range {α β : Type*} (f : α → β) (s : Multiset β)
    (hs : ∀ b ∈ s, b ∈ Set.range f) : ∃ t : Multiset α, t.map f = s := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, rfl⟩
  | cons b s ih =>
    obtain ⟨a, rfl⟩ := hs b (by simp)
    obtain ⟨t, ht⟩ := ih (fun b hb => hs b (Multiset.mem_cons_of_mem hb))
    exact ⟨a ::ₘ t, by rw [Multiset.map_cons, ht]⟩

/-- An admissible sequence gives one part of size $2^{k+1}-1$
for each unit of multiplicity at difference coordinate $k$. -/
noncomputable def admissibleWeightEquivPartitions (d : ℕ) :
    {i : AdmissibleSequence // weight i = d} ≃ RestrictedPartition steenrodParts d := by
  classical
  let f : {i : AdmissibleSequence // weight i = d} → RestrictedPartition steenrodParts d :=
    fun i => by
      let s := (differences i.val).toMultiset.map steenrodPart
      have hs (k : ℕ) (hk : k ∈ s) : k ∈ steenrodParts := by
        obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp hk
        exact ⟨j, rfl⟩
      refine ⟨⟨s, fun hk => ?_, ?_⟩, hs⟩
      · obtain ⟨j, rfl⟩ := hs _ hk
        exact steenrodPart_pos j
      · rw [sum_steenrodParts, ← weight_eq_weighted_differences, i.property]
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro i j h
    have hs := congrArg (fun p : RestrictedPartition steenrodParts d => p.val.parts) h
    change (differences i.val).toMultiset.map steenrodPart =
      (differences j.val).toMultiset.map steenrodPart at hs
    apply Subtype.ext
    apply differences_bijective.1
    have ht := Multiset.map_injective steenrodPart_injective hs
    simpa using congrArg Multiset.toFinsupp ht
  · intro p
    obtain ⟨s, hs⟩ := exists_multiset_map_of_mem_range steenrodPart p.val.parts p.property
    obtain ⟨i, hi⟩ := differences_bijective.2 s.toFinsupp
    have ht : (differences i).toMultiset.map steenrodPart = p.val.parts := by
      rw [hi, Multiset.toFinsupp_toMultiset, hs]
    have hw : weight i = d := by
      rw [weight_eq_weighted_differences, ← sum_steenrodParts, ht, p.val.parts_sum]
    exact ⟨⟨i, hw⟩, Subtype.ext (Nat.Partition.ext ht)⟩

theorem admissible_weight_card (d : ℕ) :
    Nat.card {i : AdmissibleSequence // weight i = d} =
      Nat.card (RestrictedPartition steenrodParts d) :=
  Nat.card_congr (admissibleWeightEquivPartitions d)

end JointGeometry.GEO13
