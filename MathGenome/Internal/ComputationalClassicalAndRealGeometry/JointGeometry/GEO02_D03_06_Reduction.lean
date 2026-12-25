import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_A04
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_06_CompactInput
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_06_SparsePrint
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_06_DensePrint
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_06_Reduction
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.List.Sort
import Mathlib.Algebra.BigOperators.Fin

namespace JointGeometry.ReplacementReduction

open Specs.JointGeometry.ReplacementReduction
open Specs.JointGeometry.BinaryModel
open Specs.JointGeometry

private theorem weight_eq {n : ℕ} (w : WordData n) :
    weight w = WordDefs.length w.value := by
  change weight w = Finsupp.degree w.value
  induction w with
  | nil => rfl
  | cons p ps ih =>
    change p.2 + weight ps = Finsupp.degree (Finsupp.single p.1 p.2 + WordData.value ps)
    rw [map_add, Finsupp.degree_single, ih]

theorem bounded_correct : BoundedCorrect := by
  intro d a
  simp only [bounded, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, weight_eq,
    ReplacementInput.HasBoundedSides, ReplacementInput.ruleValues, List.forall_mem_map]

private theorem difference_value {n : ℕ} (u v : WordData n) :
    (difference u v).value = WordDefs.binomial (u.value, v.value) := by
  simp [difference, PolynomialData.value, WordDefs.binomial, WordDefs.monomial, sub_eq_add_neg]

private noncomputable def compress {n : ℕ} (alphabet : List (Fin n)) :
    WordDefs.Word (Fin n) →+ WordDefs.Word (Fin alphabet.length) where
  toFun w := w.sum fun i e => (alphabet.finIdxOf? i).elim 0 fun j => Finsupp.single j e
  map_zero' := by simp
  map_add' w v := by
    apply Finsupp.sum_add_index'
    · intro i
      cases alphabet.finIdxOf? i <;> simp
    · intro i a b
      cases alphabet.finIdxOf? i <;> simp [Finsupp.single_add]

private theorem compress_single {n : ℕ} (alphabet : List (Fin n)) (i : Fin n) (e : ℕ) :
    compress alphabet (Finsupp.single i e) =
      (alphabet.finIdxOf? i).elim 0 (fun j => Finsupp.single j e) := by
  change (Finsupp.single i e).sum (fun a m => (alphabet.finIdxOf? a).elim 0
    (fun j => Finsupp.single j m)) = _
  apply Finsupp.sum_single_index
  cases alphabet.finIdxOf? i <;> simp

private theorem renumber_value {n : ℕ} (alphabet : List (Fin n)) (w : WordData n) :
    (renumber alphabet w).value = compress alphabet w.value := by
  induction w with
  | nil => exact (map_zero (compress alphabet)).symm
  | cons p ps ih =>
    obtain ⟨i, e⟩ := p
    change _ = compress alphabet (Finsupp.single i e + WordData.value ps)
    rw [map_add, compress_single, ← ih]
    cases he : e with
    | zero =>
      simp [renumber]
      cases alphabet.finIdxOf? i <;> simp
    | succ e =>
      cases hi : alphabet.finIdxOf? i <;>
        simp [renumber, hi, WordData.value]

private noncomputable def expand {n : ℕ} (alphabet : List (Fin n)) :
    WordDefs.Word (Fin alphabet.length) →+ WordDefs.Word (Fin n) :=
  Finsupp.mapDomain.addMonoidHom alphabet.get

private theorem expand_renumber {n : ℕ} (alphabet : List (Fin n)) (w : WordData n)
    (h : ∀ p ∈ w, p.2 ≠ 0 → p.1 ∈ alphabet) :
    expand alphabet (renumber alphabet w).value = w.value := by
  induction w with
  | nil => exact map_zero (expand alphabet)
  | cons p ps ih =>
    obtain ⟨i, e⟩ := p
    have hr : expand alphabet (renumber alphabet ps).value = WordData.value ps :=
      ih (fun p hp => h p (List.mem_cons_of_mem _ hp))
    change _ = Finsupp.single i e + WordData.value ps
    by_cases he : e = 0
    · simpa [renumber, he] using hr
    · have hm := h (i, e) List.mem_cons_self he
      cases hi : alphabet.finIdxOf? i with
      | none => exact False.elim ((List.finIdxOf?_eq_none_iff.mp hi) hm)
      | some j =>
        have hj : alphabet.get j = i := (List.finIdxOf?_eq_some_iff.mp hi).1
        have hcons : renumber alphabet ((i, e) :: ps) = (j, e) :: renumber alphabet ps := by
          simp [renumber, he, hi]
        rw [hcons]
        change expand alphabet (Finsupp.single j e + (renumber alphabet ps).value) = _
        rw [map_add, hr]
        change Finsupp.mapDomain alphabet.get (Finsupp.single j e) + _ = _
        rw [Finsupp.mapDomain_single, hj]

private theorem mem_letters {a : ReplacementInput} {p : Fin a.arity × ℕ}
    (hp : p ∈ (a.rules.flatMap fun (u, v) => u ++ v) ++ a.left ++ a.right)
    (he : p.2 ≠ 0) : p.1 ∈ letters a := by
  rw [letters, List.mem_eraseDups, List.mem_filterMap]
  exact ⟨p, hp, by simp [he]⟩

private theorem left_letters (a : ReplacementInput) :
    ∀ p ∈ a.left, p.2 ≠ 0 → p.1 ∈ letters a := by
  intro p hp
  exact mem_letters (List.mem_append_left _ (List.mem_append_right _ hp))

private theorem right_letters (a : ReplacementInput) :
    ∀ p ∈ a.right, p.2 ≠ 0 → p.1 ∈ letters a := by
  intro p hp
  exact mem_letters (List.mem_append_right _ hp)

private theorem rule_letters (a : ReplacementInput) (r : WordData a.arity × WordData a.arity)
    (hr : r ∈ a.rules) : ∀ p ∈ r.1 ++ r.2, p.2 ≠ 0 → p.1 ∈ letters a := by
  intro p hp
  apply mem_letters
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨r, hr, hp⟩))

private def mapRules {σ τ : Type} (f : WordDefs.Word σ →+ WordDefs.Word τ)
    (rules : List (WordDefs.Word σ × WordDefs.Word σ)) :
    List (WordDefs.Word τ × WordDefs.Word τ) :=
  rules.map fun (u, v) => (f u, f v)

private theorem map_joined {σ τ : Type} (f : WordDefs.Word σ →+ WordDefs.Word τ)
    {rules : List (WordDefs.Word σ × WordDefs.Word σ)} {u v : WordDefs.Word σ}
    (h : WordDefs.Joined rules u v) : WordDefs.Joined (mapRules f rules) (f u) (f v) := by
  obtain ⟨path, hu, hv, hc⟩ := h
  refine ⟨path.map f, by simp [hu], by simp [hv], ?_⟩
  apply List.isChain_map_of_isChain _ _ hc
  intro x y hs
  obtain ⟨r, hr, c, hxy⟩ := hs
  refine ⟨(f r.1, f r.2), List.mem_map.mpr ⟨r, hr, rfl⟩, f c, ?_⟩
  rcases hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · exact Or.inl ⟨by rw [hx, map_add], by rw [hy, map_add]⟩
  · exact Or.inr ⟨by rw [hx, map_add], by rw [hy, map_add]⟩

private noncomputable def numberedRules (a : ReplacementInput) :
    List (WordDefs.Word (Fin (letters a).length) × WordDefs.Word (Fin (letters a).length)) :=
  a.rules.map fun (u, v) =>
    ((renumber (letters a) u).value, (renumber (letters a) v).value)

private theorem numberedRules_eq (a : ReplacementInput) :
    numberedRules a = mapRules (compress (letters a)) a.ruleValues := by
  simp only [numberedRules, mapRules, ReplacementInput.ruleValues, List.map_map]
  apply List.map_congr_left
  rintro ⟨u, v⟩ _
  exact Prod.ext (renumber_value _ _) (renumber_value _ _)

private theorem expand_numberedRules (a : ReplacementInput) :
    mapRules (expand (letters a)) (numberedRules a) = a.ruleValues := by
  simp only [numberedRules, mapRules, ReplacementInput.ruleValues, List.map_map]
  apply List.map_congr_left
  rintro ⟨u, v⟩ hr
  exact Prod.ext
    (expand_renumber _ _ fun p hp => rule_letters a (u, v) hr p (List.mem_append_left _ hp))
    (expand_renumber _ _ fun p hp => rule_letters a (u, v) hr p (List.mem_append_right _ hp))

theorem translation_correct : TranslationCorrect := by
  intro a
  let alphabet := letters a
  let u := (renumber alphabet a.left).value
  let v := (renumber alphabet a.right).value
  have hs : (translate a).generators.map PolynomialData.value =
      (numberedRules a).map WordDefs.binomial := by
    simp only [translate, numberedRules, List.map_map]
    apply List.map_congr_left
    rintro ⟨x, y⟩ _
    exact difference_value _ _
  change a.Accepts ↔ (difference (renumber alphabet a.left) (renumber alphabet a.right)).value ∈
    Ideal.span {p | p ∈ (translate a).generators.map PolynomialData.value}
  rw [difference_value, hs]
  have hset : {p | p ∈ (numberedRules a).map WordDefs.binomial} =
      WordDefs.binomial '' {r | r ∈ numberedRules a} := by
    ext p
    simp [List.mem_map]
  change a.Accepts ↔ WordDefs.binomial (u, v) ∈
    Ideal.span {p | p ∈ (numberedRules a).map WordDefs.binomial}
  rw [hset]
  exact Iff.trans (show a.Accepts ↔ Word.Joined (numberedRules a) u v from by
    constructor
    · intro h
      have hm := map_joined (compress alphabet) h
      change Word.Joined (mapRules (compress (letters a)) a.ruleValues)
        (compress alphabet a.left.value) (compress alphabet a.right.value) at hm
      rw [← numberedRules_eq a, ← renumber_value, ← renumber_value] at hm
      exact hm
    · intro h
      have hu : expand alphabet u = a.left.value := expand_renumber _ _ (left_letters a)
      have hv : expand alphabet v = a.right.value := expand_renumber _ _ (right_letters a)
      have hm := map_joined (expand alphabet) h
      change Word.Joined (mapRules (expand (letters a)) (numberedRules a))
        (expand alphabet u) (expand alphabet v) at hm
      rw [expand_numberedRules, hu, hv] at hm
      exact hm
    ) (Word.binomial_mem_ruleIdeal_iff_joined (numberedRules a) u v).symm

private theorem eraseDups_sublist {α : Type} [BEq α] (xs : List α) :
    List.Sublist xs.eraseDups xs := by
  match xs with
  | [] => exact List.Sublist.refl _
  | a :: as =>
    rw [List.eraseDups_cons]
    exact ((eraseDups_sublist (as.filter fun b => !b == a)).trans
      List.filter_sublist).cons_cons a
termination_by xs.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

private theorem eraseDups_nodup {α : Type} [BEq α] [LawfulBEq α] (xs : List α) :
    xs.eraseDups.Nodup := by
  match xs with
  | [] => simp
  | a :: as =>
    rw [List.eraseDups_cons, List.nodup_cons]
    refine ⟨?_, eraseDups_nodup (as.filter fun b => !b == a)⟩
    simp [List.mem_eraseDups]
termination_by xs.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

/-- Every positive exponent record contributes its letter to the compact alphabet. -/
theorem mem_letters_iff (a : ReplacementInput) (i : Fin a.arity) :
    i ∈ letters a ↔ ∃ e ≠ 0,
      (i, e) ∈ (a.rules.flatMap fun (u, v) => u ++ v) ++ a.left ++ a.right := by
  constructor
  · intro hm
    simp only [letters, List.mem_eraseDups, List.mem_filterMap] at hm
    obtain ⟨⟨j, e⟩, he, hj⟩ := hm
    by_cases hz : e = 0
    · simp [hz] at hj
    · simp [hz] at hj
      subst j
      exact ⟨e, hz, he⟩
  · rintro ⟨e, he, hm⟩
    exact mem_letters hm he

theorem letters_nodup (a : ReplacementInput) : (letters a).Nodup :=
  eraseDups_nodup _

private theorem flatten_length_le_code (a : ReplacementInput) :
    (((a.rules.flatMap fun (u, v) => u ++ v) ++ a.left ++ a.right)).length ≤
      (encodeReplacement a).length := by
  have wordBound {n : ℕ} (w : WordData n) : w.length ≤ (encodeWord w).length := by
    have main : w.length ≤ (w.flatMap (encodePair encodeSymbol encodeNat)).length := by
      induction w with
      | nil => simp
      | cons p ps ih =>
        have hn : (encodeNat p.2).length = 2 * p.2.size + 1 := BinaryModel.encodeNat_length p.2
        simp only [List.length_cons, List.flatMap_cons, List.length_append, encodePair] at *
        omega
    simp only [encodeWord, encodeList, List.length_append]
    omega
  have ruleBound (rs : List (WordData a.arity × WordData a.arity)) :
      (rs.flatMap fun (u, v) => u ++ v).length ≤
        (rs.flatMap (encodePair encodeWord encodeWord)).length := by
    induction rs with
    | nil => simp
    | cons p ps ih =>
      obtain ⟨u, v⟩ := p
      have hu := wordBound u
      have hv := wordBound v
      simp only [List.flatMap_cons, List.length_append, encodePair] at *
      omega
  have hr := ruleBound a.rules
  have hl := wordBound a.left
  have ht := wordBound a.right
  simp only [encodeReplacement, encodeList, List.length_append] at *
  omega

private theorem letters_length_le (a : ReplacementInput) :
    (letters a).length ≤ (encodeReplacement a).length := by
  unfold letters
  exact (eraseDups_sublist _).length_le.trans
    ((List.length_filterMap_le _ _).trans (flatten_length_le_code a))

private theorem weight_renumber {n : ℕ} (alphabet : List (Fin n)) (w : WordData n)
    (h : ∀ p ∈ w, p.2 ≠ 0 → p.1 ∈ alphabet) :
    weight (renumber alphabet w) = weight w := by
  induction w with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨i, e⟩ := p
    have hp := ih (fun p hp => h p (List.mem_cons_of_mem _ hp))
    by_cases he : e = 0
    · simpa [renumber, weight, he] using hp
    · have hm := h (i, e) List.mem_cons_self he
      cases hi : alphabet.finIdxOf? i with
      | none => exact False.elim ((List.finIdxOf?_eq_none_iff.mp hi) hm)
      | some j =>
        have hc : renumber alphabet ((i, e) :: ps) = (j, e) :: renumber alphabet ps := by
          simp [renumber, hi, he]
        rw [hc]
        exact congrArg (e + ·) hp

theorem translation_bounds : TranslationBounds := by
  intro d a hb
  have h := (bounded_correct d a).mpr hb
  simp only [bounded, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨hr, hl, hv⟩ := h
  refine ⟨letters_length_le a, ?_, ?_⟩
  · intro p hp
    obtain ⟨⟨u, v⟩, hm, rfl⟩ := List.mem_map.mp hp
    have h := hr (u, v) hm
    have hu := weight_renumber (letters a) u
      (fun x hx => rule_letters a (u, v) hm x (List.mem_append_left _ hx))
    have hv' := weight_renumber (letters a) v
      (fun x hx => rule_letters a (u, v) hm x (List.mem_append_right _ hx))
    intro t ht
    change t ∈ difference (renumber (letters a) u) (renumber (letters a) v) at ht
    rw [difference] at ht
    rcases List.mem_cons.mp ht with he | he
    · subst t
      exact ⟨Or.inl rfl, hu.trans_le h.1⟩
    · have he' := List.mem_singleton.mp he
      subst t
      exact ⟨Or.inr rfl, hv'.trans_le h.2⟩
  · intro t ht
    change t ∈ difference (renumber (letters a) a.left) (renumber (letters a) a.right) at ht
    rw [difference] at ht
    rcases List.mem_cons.mp ht with he | he
    · subst t
      exact ⟨Or.inl rfl, (weight_renumber _ _ (left_letters a)).trans hl⟩
    · have he' := List.mem_singleton.mp he
      subst t
      exact ⟨Or.inr rfl, (weight_renumber _ _ (right_letters a)).trans hv⟩

private theorem nil_not_ideal : ¬ idealMembershipLanguage [] := by
  rintro ⟨b, h, _⟩
  have hn : (encodeNat b.arity).length ≤ (encodeIdeal b).length := by
    simp [encodeIdeal]
  rw [← h, List.length_nil, BinaryModel.encodeNat_length] at hn
  omega

theorem sparse_correct : SparseCorrect := by
  intro d x
  constructor
  · rintro ⟨a, rfl, hb, ha⟩
    have hr : readReplacement (encodeReplacement a) = some (a, []) := by
      simpa using BinaryModel.readReplacement_encodeReplacement a []
    simp only [sparseOutput, hr, true_and, (bounded_correct d a).mpr hb, ↓reduceIte]
    exact ⟨translate a, rfl, (translation_correct a).mp ha⟩
  · intro h
    unfold sparseOutput at h
    split at h
    next a hr =>
      split at h
      next hb =>
        obtain ⟨he, hb⟩ := hb
        exact ⟨a, he.symm, (bounded_correct d a).mp hb, (translation_correct a).mpr
          ((BinaryModel.idealMembershipLanguage_encode (translate a)).mp h)⟩
      next => exact (nil_not_ideal h).elim
    next => exact (nil_not_ideal h).elim


private theorem mem_tuples {n k : ℕ} {t : List (Fin (n + 1))} :
    t ∈ tuples n k ↔ t.length = k := by
  induction k generalizing t with
  | zero => simp [tuples]
  | succ k ih =>
    cases t with
    | nil => simp [tuples]
    | cons i t =>
      simp [tuples, List.mem_flatMap, List.mem_map, ih]

private theorem tuples_nodup (n k : ℕ) : (tuples n k).Nodup := by
  induction k with
  | zero => simp [tuples]
  | succ k ih =>
    rw [tuples, List.nodup_flatMap]
    refine ⟨fun i _ => ih.map (fun _ _ h => (List.cons.inj h).2), ?_⟩
    apply (List.nodup_finRange (n + 1)).imp
    intro i j hij
    unfold Function.onFun
    rw [List.disjoint_left]
    intro z hi hj
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hi
    obtain ⟨v, _, he⟩ := List.mem_map.mp hj
    exact hij (List.cons.inj he).1.symm

private theorem tuples_length (n k : ℕ) : (tuples n k).length = (n + 1) ^ k := by
  induction k with
  | zero => simp [tuples]
  | succ k ih =>
    simp [tuples, List.length_flatMap, List.map_const', ih,
      pow_succ, Nat.mul_comm]

private def unpackSlots {n : ℕ} (t : List (Fin (n + 1))) : WordData n :=
  t.filterMap fun i => if h : i.val < n then some (⟨i.val, h⟩, 1) else none

private theorem unpack_count {n : ℕ} (t : List (Fin (n + 1))) (i : Fin n) :
    (unpackSlots t).value i = t.count i.castSucc := by
  induction t with
  | nil => simp [unpackSlots, WordData.value]
  | cons j t ih =>
    by_cases hj : j.val < n
    · have hc : unpackSlots (j :: t) = (⟨j.val, hj⟩, 1) :: unpackSlots t := by
        simp [unpackSlots, hj]
      rw [hc]
      change ((Finsupp.single (⟨j.val, hj⟩ : Fin n) 1 + (unpackSlots t).value : Fin n →₀ ℕ)) i = _
      have he : (⟨j.val, hj⟩ : Fin n) = i ↔ j = i.castSucc := by
        simp only [Fin.ext_iff, Fin.val_castSucc]
      by_cases hj' : j = i.castSucc
      · simp [Finsupp.add_apply, ih, hj', Nat.add_comm]
      · simp [Finsupp.add_apply, ih, he, hj']
    · have hc : unpackSlots (j :: t) = unpackSlots t := by simp [unpackSlots, hj]
      have he : j ≠ i.castSucc := fun h => hj (h.symm ▸ i.isLt)
      simp [hc, ih, he]

private theorem unpack_weight_le {n : ℕ} (t : List (Fin (n + 1))) :
    weight (unpackSlots t) ≤ t.length := by
  induction t with
  | nil => exact Nat.zero_le _
  | cons j t ih =>
    unfold unpackSlots at *
    by_cases hj : j.val < n
    · simp only [List.filterMap_cons, hj, ↓reduceDIte] at *
      simpa [weight, Nat.add_comm] using Nat.add_le_add_right ih 1
    · simp only [List.filterMap_cons, hj, ↓reduceDIte] at *
      exact ih.trans (Nat.le_succ _)

private theorem last_count {n : ℕ} (t : List (Fin (n + 1))) :
    (∑ i : Fin n, t.count i.castSucc) + t.count (Fin.last n) = t.length := by
  have h := Multiset.sum_count_eq_card (s := (Finset.univ : Finset (Fin (n + 1))))
    (m := (t : Multiset (Fin (n + 1)))) (by simp)
  rw [Fin.sum_univ_castSucc] at h
  simpa only [Multiset.coe_count, Multiset.coe_card] using h

private theorem unpack_inj_sorted {n : ℕ} {s t : List (Fin (n + 1))}
    (hs : s.Pairwise (· ≤ ·)) (ht : t.Pairwise (· ≤ ·)) (hlen : s.length = t.length)
    (h : (unpackSlots s).value = (unpackSlots t).value) : s = t := by
  have hcount (i : Fin n) : s.count i.castSucc = t.count i.castSucc := by
    simpa only [unpack_count] using congrArg (fun w => w i) h
  have hsum : (∑ i : Fin n, s.count i.castSucc) = ∑ i : Fin n, t.count i.castSucc :=
    Finset.sum_congr rfl fun i _ => hcount i
  have hlast : s.count (Fin.last n) = t.count (Fin.last n) := by
    have h₁ := last_count s
    have h₂ := last_count t
    omega
  exact List.Perm.eq_of_pairwise' hs ht (List.perm_iff_count.mpr (Fin.lastCases hlast hcount))

theorem dense_enumeration : DenseEnumeration := by
  intro n k
  have hd : (denseWords n k).map WordData.value =
      ((tuples n k).filter fun t => decide (t.Pairwise (· ≤ ·))).map
        (fun t => (unpackSlots t).value) := by
    simp only [denseWords, List.map_map]
    rfl
  rw [hd]
  refine ⟨?_, ?_, ?_⟩
  · apply (List.nodup_map_iff_inj_on ((tuples_nodup n k).filter _)).mpr
    intro s hs t ht h
    simp only [List.mem_filter, decide_eq_true_eq, mem_tuples] at hs ht
    exact unpack_inj_sorted hs.2 ht.2 (hs.1.trans ht.1.symm) h
  · intro w
    constructor
    · rintro hw
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hw
      obtain ⟨hlen, _⟩ := List.mem_filter.mp ht
      rw [mem_tuples] at hlen
      simpa only [weight_eq, hlen] using unpack_weight_le t
    · intro hw
      obtain ⟨v, hv⟩ := Quotient.exists_rep (Finsupp.toMultiset w)
      have hcard : v.length = WordDefs.length w := by
        exact (congrArg Multiset.card hv).trans (Finsupp.card_toMultiset w)
      let s := v.map Fin.castSucc ++ List.replicate (k - v.length) (Fin.last n)
      let t := s.mergeSort (· ≤ ·)
      have hp : t.Perm s := List.mergeSort_perm _ _
      have hsl : s.length = k := by
        simp [s]
        omega
      have hsort : t.Pairwise (· ≤ ·) := List.pairwise_mergeSort' _ _
      refine List.mem_map.mpr ⟨t, List.mem_filter.mpr
        ⟨mem_tuples.mpr (hp.length_eq.trans hsl), decide_eq_true_eq.mpr hsort⟩, ?_⟩
      ext i
      rw [unpack_count, List.perm_iff_count.mp hp]
      have hn : i.castSucc ≠ Fin.last n := by simp
      rw [show s.count i.castSucc = v.count i by
        simp [s, List.count_append, List.count_replicate, Ne.symm hn,
          List.count_map_of_injective _ _ (fun _ _ => Fin.castSucc_inj.mp)]]
      simpa only [Multiset.quot_mk_to_coe, Multiset.coe_count] using
        (congrArg (fun m : Multiset (Fin n) => m.count i) hv).trans (Finsupp.count_toMultiset w i)
  · simpa only [denseWords, List.length_map, tuples_length] using
      List.length_filter_le (fun t : List (Fin (n + 1)) => decide (t.Pairwise (· ≤ ·))) (tuples n k)


private theorem zip_coefficients {n : ℕ} (p : MvPolynomial (Fin n) ℚ)
    (ws : List (WordData n)) (h : (ws.map WordData.value).Nodup)
    (m : Word (Fin n)) :
    (PolynomialData.value ((ws.map fun w => p.coeff (WordData.value w)).zip ws)).coeff m =
      if m ∈ ws.map WordData.value then p.coeff m else 0 := by
  classical
  induction ws with
  | nil => simp [PolynomialData.value]
  | cons w ws ih =>
    have hn := List.nodup_cons.mp h
    change (MvPolynomial.monomial w.value (p.coeff w.value) +
      (PolynomialData.value ((ws.map fun w => p.coeff (WordData.value w)).zip ws))).coeff m =
      ite (m ∈ w.value :: ws.map WordData.value) _ _
    have hadd (u v : MvPolynomial (Fin n) ℚ) :
        (u + v).coeff m = u.coeff m + v.coeff m :=
      map_add (MvPolynomial.coeffAddMonoidHom m) u v
    rw [hadd, ih hn.2, MvPolynomial.coeff_monomial]
    by_cases hw : w.value = m
    · subst m
      simp [hn.1]
    · simp [List.mem_cons, hw, Ne.symm hw]

private theorem coeff_zero_of_weight_lt {n k : ℕ} (p : PolynomialData n)
    (h : ∀ t ∈ p, weight t.2 ≤ k) {m : Word (Fin n)} (hm : k < Word.length m) :
    p.value.coeff m = 0 := by
  induction p with
  | nil => simp [PolynomialData.value]
  | cons t ts ih =>
    change (MvPolynomial.monomial t.2.value t.1 + (PolynomialData.value ts)).coeff m = 0
    have ht := h t List.mem_cons_self
    rw [weight_eq] at ht
    have he : t.2.value ≠ m := by
      intro he
      rw [he] at ht
      exact (Nat.not_lt_of_ge ht) hm
    simp [he, ih (fun a ha => h a (List.mem_cons_of_mem _ ha))]

private theorem dense_data_value {n k : ℕ} (p : PolynomialData n)
    (h : ∀ t ∈ p, weight t.2 ≤ k) :
    (denseData n k (denseCoefficients k p)).value = p.value := by
  ext m
  change (PolynomialData.value (((denseWords n k).map fun w =>
    p.value.coeff (WordData.value w)).zip (denseWords n k))).coeff m = p.value.coeff m
  obtain ⟨hn, hm, _⟩ := dense_enumeration n k
  rw [zip_coefficients p.value _ hn]
  split
  next => rfl
  next hc => exact (coeff_zero_of_weight_lt p h (Nat.lt_of_not_ge (mt (hm m).mpr hc))).symm

private def denseRead : Parser (ℕ × List (List ℚ) × List ℚ) :=
  readPair readNat (readPair (readList (readList readRat)) (readList readRat))

private theorem dense_read_encode :
    BinaryModel.ReadsCode denseRead
      (fun (a : ℕ × List (List ℚ) × List ℚ) => denseEncode a.1 a.2.1 a.2.2) := by
  simpa [denseRead, denseEncode, encodePair, List.append_assoc] using
    BinaryModel.readPair_encodePair BinaryModel.readNat_encodeNat
      (BinaryModel.readPair_encodePair
        (BinaryModel.readList_encodeList (BinaryModel.readList_encodeList BinaryModel.readRat_encodeRat))
        (BinaryModel.readList_encodeList BinaryModel.readRat_encodeRat))

private theorem dense_criterion (k : ℕ) {n : ℕ} {gs : List (List ℚ)} {q : List ℚ}
    (hg : ∀ g ∈ gs, g.length = (denseWords n k).length) (hq : q.length = (denseWords n k).length) :
    denseLanguage k (denseEncode n gs q) ↔
      (denseData n k q).value ∈ Ideal.span {p | p ∈ gs.map (fun g => (denseData n k g).value)} := by
  constructor
  · rintro ⟨n', gs', q', he, _, _, hp⟩
    have he' : (n, gs, q) = (n', gs', q') := dense_read_encode.injective he
    cases he'
    exact hp
  · exact fun hp => ⟨n, gs, q, rfl, hg, hq, hp⟩

private theorem dense_translation (d : ℕ) (a : ReplacementInput)
    (ha : a.HasBoundedSides d) :
    (translate a).Accepts ↔
    denseLanguage (max d 1) (denseEncode (translate a).arity
      ((translate a).generators.map (denseCoefficients (max d 1)))
      (denseCoefficients (max d 1) (translate a).query)) := by
  let b := translate a
  let k := max d 1
  have hg : ∀ g ∈ b.generators.map (denseCoefficients k),
      g.length = (denseWords b.arity k).length := by
    intro g hg
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hg
    exact List.length_map _
  have hq : (denseCoefficients k b.query).length = (denseWords b.arity k).length :=
    List.length_map _
  rw [dense_criterion k hg hq]
  obtain ⟨_, hb, hquery⟩ := translation_bounds d a ha
  have heq : (denseData b.arity k (denseCoefficients k b.query)).value = b.query.value :=
    dense_data_value _ fun t ht => ((hquery t ht).2).trans_le (le_max_right d 1)
  have hgs : ((b.generators.map (denseCoefficients k)).map
      (fun g => (denseData b.arity k g).value)) = b.generators.map PolynomialData.value := by
    rw [List.map_map]
    apply List.map_congr_left
    intro p hp
    exact dense_data_value _ fun t ht => ((hb p hp t ht).2).trans (le_max_left d 1)
  rw [heq, hgs]
  rfl

private theorem nil_not_dense (k : ℕ) : ¬ denseLanguage k [] := by
  rintro ⟨n, gs, q, h, _⟩
  have hn : (encodeNat n).length ≤ (denseEncode n gs q).length := by simp [denseEncode]
  rw [← h, List.length_nil, BinaryModel.encodeNat_length] at hn
  omega

theorem dense_correct : DenseCorrect := by
  intro d x
  constructor
  · rintro ⟨a, rfl, hb, ha⟩
    have hr : readReplacement (encodeReplacement a) = some (a, []) := by
      simpa using BinaryModel.readReplacement_encodeReplacement a []
    simp only [denseOutput, hr, true_and, (bounded_correct d a).mpr hb, ↓reduceIte]
    exact (dense_translation d a hb).mp ((translation_correct a).mp ha)
  · intro h
    unfold denseOutput at h
    split at h
    next a hr =>
      split at h
      next hb =>
        obtain ⟨he, hb⟩ := hb
        have hh := (bounded_correct d a).mp hb
        exact ⟨a, he.symm, hh, (translation_correct a).mpr ((dense_translation d a hh).mpr h)⟩
      next => exact (nil_not_dense _ h).elim
    next => exact (nil_not_dense _ h).elim


private theorem nat_code_length_le (n : ℕ) : (encodeNat n).length ≤ 2 * n + 1 := by
  rw [BinaryModel.encodeNat_length]
  have hn : n.size ≤ n := Nat.size_le.mpr (Nat.lt_two_pow_self)
  omega

private theorem flatMap_bound {α : Type} (f : α → Bits) (xs : List α) (B : ℕ)
    (h : ∀ x ∈ xs, (f x).length ≤ B) :
    (xs.flatMap f).length ≤ xs.length * B := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    omega

private theorem encodeList_bound {α : Type} (f : α → Bits) (xs : List α) (B : ℕ)
    (h : ∀ x ∈ xs, (f x).length ≤ B) :
    (encodeList f xs).length ≤ 2 * xs.length + 1 + xs.length * B := by
  simpa only [encodeList, List.length_append] using
    Nat.add_le_add (nat_code_length_le xs.length) (flatMap_bound _ _ _ h)

private theorem rules_count_le (a : ReplacementInput) :
    a.rules.length ≤ (encodeReplacement a).length := by
  have fn {n : ℕ} (xs : List (WordData n × WordData n)) :
      xs.length ≤ (xs.flatMap (encodePair encodeWord encodeWord)).length := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      have hn : (encodeNat x.1.length).length = 2 * x.1.length.size + 1 :=
        BinaryModel.encodeNat_length _
      simp only [List.flatMap_cons, List.length_append, List.length_cons,
        encodePair, encodeWord, encodeList] at *
      omega
  have h := fn a.rules
  simp only [encodeReplacement, encodeList, List.length_append]
  omega

private theorem difference_coeff {n : ℕ} (u v : WordData n) (m : Word (Fin n)) :
    (difference u v).value.coeff m = 0 ∨
      (difference u v).value.coeff m = 1 ∨ (difference u v).value.coeff m = -1 := by
  rw [difference_value]
  let f : MvPolynomial (Fin n) ℚ →+ ℚ := MvPolynomial.coeffAddMonoidHom m
  let a := MvPolynomial.monomial u.value (1 : ℚ)
  let b := MvPolynomial.monomial v.value (1 : ℚ)
  change f (a - b) = 0 ∨ f (a - b) = 1 ∨ f (a - b) = -1
  simp only [map_sub]
  change a.coeff m - b.coeff m = 0 ∨ a.coeff m - b.coeff m = 1 ∨ a.coeff m - b.coeff m = -1
  simp only [a, b, MvPolynomial.coeff_monomial]
  split <;> split <;> norm_num

private theorem signedRat_length (r : ℚ) (h : r = 0 ∨ r = 1 ∨ r = -1) :
    (encodeRat r).length ≤ 7 := by
  rcases h with rfl | rfl | rfl <;> decide

private theorem dense_poly_length {n : ℕ} (k : ℕ) (u v : WordData n) :
    (encodeList encodeRat (denseCoefficients k (difference u v))).length ≤
      9 * (n + 1) ^ k + 1 := by
  have h := encodeList_bound encodeRat (denseCoefficients k (difference u v)) 7 (by
    intro r hr
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hr
    exact signedRat_length _ (difference_coeff u v w.value))
  have hm : (denseCoefficients k (difference u v)).length ≤ (n + 1) ^ k := by
    simpa only [denseCoefficients, List.length_map] using (dense_enumeration n k).2.2
  omega

/-- Explicit polynomial bit-length bound for the dense output, including list headers. -/
theorem dense_output_length (d : ℕ) (x : Bits) :
    (denseOutput d x).length ≤
      4 * x.length + 2 + (x.length + 1) * (9 * (x.length + 1) ^ (max d 1) + 1) := by
  unfold denseOutput
  split
  next a hr =>
    split
    next hb =>
      obtain ⟨he, _⟩ := hb
      let b := translate a
      let k := max d 1
      let B := 9 * (x.length + 1) ^ k + 1
      have hn : b.arity ≤ x.length := he ▸ letters_length_le a
      have hr : b.generators.length ≤ x.length := by
        rw [← he]
        simpa [b, translate] using rules_count_le a
      have hm : 9 * (b.arity + 1) ^ k + 1 ≤ B :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) _
      have hg : (encodeList (encodeList encodeRat) (b.generators.map (denseCoefficients k))).length
          ≤ 2 * b.generators.length + 1 + b.generators.length * B := by
        have h := encodeList_bound (encodeList encodeRat)
          (b.generators.map (denseCoefficients k)) B (by
          intro cs hc
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc
          change p ∈ a.rules.map (fun (u, v) =>
            difference (renumber (letters a) u) (renumber (letters a) v)) at hp
          obtain ⟨⟨u, v⟩, _, rfl⟩ := List.mem_map.mp hp
          exact (dense_poly_length _ _ _).trans hm)
        simpa only [List.length_map] using h
      have hq : (encodeList encodeRat (denseCoefficients k b.query)).length ≤ B :=
        (dense_poly_length k (renumber (letters a) a.left) (renumber (letters a) a.right)).trans hm
      have ha := nat_code_length_le b.arity
      have hmul := Nat.mul_le_mul_right B hr
      change (denseEncode b.arity (b.generators.map (denseCoefficients k))
        (denseCoefficients k b.query)).length ≤ 4 * x.length + 2 + (x.length + 1) * B
      simp only [denseEncode, List.length_append, Nat.add_mul, one_mul]
      omega
    next => simp
  next => simp


private theorem renumber_positive {n : ℕ} (alphabet : List (Fin n)) (w : WordData n) :
    ∀ t ∈ renumber alphabet w, 1 ≤ t.2 := by
  intro t ht
  obtain ⟨⟨i, e⟩, _, hm⟩ := List.mem_filterMap.mp ht
  by_cases he : e = 0
  · simp [he] at hm
  · cases hi : alphabet.finIdxOf? i <;> simp [he, hi] at hm
    subst t
    omega

private theorem word_code_bound {n k : ℕ} (w : WordData n)
    (hw : weight w ≤ k) (hpos : ∀ t ∈ w, 1 ≤ t.2) :
    (encodeWord w).length ≤ 2 * k + 1 + k * (2 * n + 2 * k + 2) := by
  have hlen : w.length ≤ k := by
    have h := List.length_le_sum_of_one_le (w.map Prod.snd) (by
      intro e he
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp he
      exact hpos t ht)
    exact (show w.length ≤ weight w by simpa only [List.length_map, weight] using h).trans hw
  have he (t : Fin n × ℕ) (ht : t ∈ w) : t.2 ≤ k := by
    have h : t.2 ≤ (w.map Prod.snd).sum :=
      List.le_sum_of_mem (List.mem_map.mpr ⟨t, ht, rfl⟩)
    exact h.trans hw
  have hp := encodeList_bound (encodePair encodeSymbol encodeNat) w (2 * n + 2 * k + 2)
    (by
      intro t ht
      have hi := nat_code_length_le t.1.val
      have hj := nat_code_length_le t.2
      have hl := t.1.isLt
      have hz := he t ht
      simp only [encodePair, encodeSymbol, List.length_append]
      omega)
  have hm := Nat.mul_le_mul_right (2 * n + 2 * k + 2) hlen
  unfold encodeWord
  omega

private theorem sparse_poly_length {n k : ℕ} (u v : WordData n)
    (hu : weight u ≤ k) (hv : weight v ≤ k)
    (hup : ∀ t ∈ u, 1 ≤ t.2) (hvp : ∀ t ∈ v, 1 ≤ t.2) :
    (encodePolynomial (difference u v)).length ≤ 21 + 4 * k + 2 * (k * (2 * n + 2 * k + 2)) := by
  have h₁ := word_code_bound u hu hup
  have h₂ := word_code_bound v hv hvp
  have h₃ : (encodeNat 2).length = 5 := by decide
  have h₄ : (encodeRat (1 : ℚ)).length = 7 := by decide
  have h₅ : (encodeRat (-1 : ℚ)).length = 7 := by decide
  simp only [encodePolynomial, difference, encodeList, List.length_cons, List.length_nil,
    List.flatMap_cons, List.flatMap_nil, encodePair, List.length_append, Nat.reduceAdd] at *
  omega

/-- Explicit polynomial bit-length bound for the sparse output. -/
theorem sparse_output_length (d : ℕ) (x : Bits) :
    let k := max d 1
    (sparseOutput d x).length ≤ 4 * x.length + 2 +
      (x.length + 1) * (21 + 4 * k + 2 * (k * (2 * x.length + 2 * k + 2))) := by
  dsimp only
  unfold sparseOutput
  split
  next a hr =>
    split
    next hb =>
      obtain ⟨he, hb⟩ := hb
      let b := translate a
      let k := max d 1
      let B (n : ℕ) := 21 + 4 * k + 2 * (k * (2 * n + 2 * k + 2))
      have hh := (bounded_correct d a).mp hb
      obtain ⟨hn, hw, hquery⟩ := translation_bounds d a hh
      have hn' : b.arity ≤ x.length := he ▸ hn
      have hr : b.generators.length ≤ x.length := by
        rw [← he]
        simpa [b, translate] using rules_count_le a
      have hB : B b.arity ≤ B x.length := by
        dsimp only [B]
        have h : 2 * b.arity + 2 * k + 2 ≤ 2 * x.length + 2 * k + 2 := by omega
        exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h)) _
      have hg := encodeList_bound encodePolynomial b.generators (B x.length) (by
        intro p hp
        have hw' := hw p hp
        change p ∈ a.rules.map (fun (u, v) =>
          difference (renumber (letters a) u) (renumber (letters a) v)) at hp
        obtain ⟨⟨u, v⟩, _, rfl⟩ := List.mem_map.mp hp
        let u' := renumber (letters a) u
        let v' := renumber (letters a) v
        have hu : weight u' ≤ d := (hw' (1, u') List.mem_cons_self).2
        have hv : weight v' ≤ d :=
          (hw' (-1, v') (List.mem_cons_of_mem _ List.mem_cons_self)).2
        exact (sparse_poly_length (k := k) u' v' (hu.trans (le_max_left d 1))
          (hv.trans (le_max_left d 1)) (renumber_positive _ _) (renumber_positive _ _)).trans hB)
      have hq : (encodePolynomial b.query).length ≤ B x.length := by
        let u' := renumber (letters a) a.left
        let v' := renumber (letters a) a.right
        have hu : weight u' = 1 := (hquery (1, u') List.mem_cons_self).2
        have hv : weight v' = 1 :=
          (hquery (-1, v') (List.mem_cons_of_mem _ List.mem_cons_self)).2
        exact (sparse_poly_length (k := k) u' v' (hu.trans_le (le_max_right d 1))
          (hv.trans_le (le_max_right d 1)) (renumber_positive _ _) (renumber_positive _ _)).trans hB
      have ha := nat_code_length_le b.arity
      have hmul := Nat.mul_le_mul_right (B x.length) hr
      change (encodeIdeal b).length ≤ 4 * x.length + 2 + (x.length + 1) * B x.length
      simp only [encodeIdeal, List.length_append, Nat.add_mul, one_mul]
      omega
    next => simp
  next => simp

private theorem compactInput_bounded {d : ℕ} {a : ReplacementInput} (ha : a.HasBoundedSides d) :
    (compactInput a).HasBoundedSides d := by
  apply (bounded_correct d _).mp
  have hb := (bounded_correct d a).mpr ha
  simp only [bounded, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hb ⊢
  obtain ⟨hr, hl, ht⟩ := hb
  refine ⟨?_, ?_, ?_⟩
  · intro r hm
    change r ∈ a.rules.map (fun (u, v) =>
      (renumber (letters a) u, renumber (letters a) v)) at hm
    obtain ⟨⟨u, v⟩, huv, rfl⟩ := List.mem_map.mp hm
    have hu := weight_renumber (letters a) u
      (fun p hp => rule_letters a (u, v) huv p (List.mem_append_left _ hp))
    have hv := weight_renumber (letters a) v
      (fun p hp => rule_letters a (u, v) huv p (List.mem_append_right _ hp))
    exact ⟨hu.trans_le (hr (u, v) huv).1, hv.trans_le (hr (u, v) huv).2⟩
  · exact (weight_renumber _ _ (left_letters a)).trans hl
  · exact (weight_renumber _ _ (right_letters a)).trans ht

private theorem printInput_compactInput (a : ReplacementInput) :
    printInput (compactInput a) = translate a := by
  simp only [compactInput, Specs.JointGeometry.ReplacementReduction.compactInput, printInput,
    translate, List.map_map, Function.comp_def]

/-- A printer correct on compact bounded inputs gives a polynomial-time
translator when preceded by the validation and compaction machines. -/
private theorem time_of_validated_printer (d : ℕ) (print : Bits → Bits)
    (render : ReplacementInput → Bits)
    (hprint : PolyTimeComputable print) (hempty : print [] = [])
    (hvalid : ∀ b : ReplacementInput, b.HasBoundedSides d →
      print (withUnaryArity b) = render b)
    (output : Bits → Bits)
    (hout : ∀ x, output x =
      match readReplacement x with
      | some (a, []) =>
        if encodeReplacement a = x ∧ bounded d a then render (compactInput a) else []
      | _ => []) :
    PolyTimeComputable output := by
  obtain ⟨compact, hcompact, hnil, hcode⟩ := compactInput_time d
  have htime : PolyTimeComputable (print ∘ compact ∘ checkReplacement d) :=
    Transducers.polyTimeComp (Transducers.polyTimeComp (checkReplacement_time d) hcompact) hprint
  have he : print ∘ compact ∘ checkReplacement d = output := by
    funext x
    rw [hout x]
    cases hread : readReplacement x with
    | none =>
        simp [Function.comp_apply, checkReplacement,
          Specs.JointGeometry.ReplacementReduction.checkReplacement, hread, hnil, hempty]
    | some parsed =>
        obtain ⟨a, rest⟩ := parsed
        cases rest with
        | nil =>
            by_cases h : encodeReplacement a = x ∧ bounded d a
            · have ha := (bounded_correct d a).mp h.2
              simp only [Function.comp_apply, checkReplacement,
                Specs.JointGeometry.ReplacementReduction.checkReplacement, hread, ite_eq_left h]
              rw [← h.1, hcode a ha, hvalid _ (compactInput_bounded ha)]
            · simp [Function.comp_apply, checkReplacement,
                Specs.JointGeometry.ReplacementReduction.checkReplacement, hread, h, hnil, hempty]
        | cons =>
            simp [Function.comp_apply, checkReplacement,
              Specs.JointGeometry.ReplacementReduction.checkReplacement, hread, hnil, hempty]
  exact he ▸ htime

theorem sparse_time : SparseTime := by
  intro d
  obtain ⟨print, htime, hnil, hcode⟩ := sparsePrint_time d
  apply time_of_validated_printer d print (fun b => encodeIdeal (printInput b))
    htime hnil hcode
  intro x
  cases hr : readReplacement x with
  | none => simp [sparseOutput, hr]
  | some parsed =>
      obtain ⟨a, rest⟩ := parsed
      cases rest <;> simp [sparseOutput, hr, printInput_compactInput]

theorem dense_time : DenseTime := by
  intro d
  obtain ⟨print, htime, hnil, hcode⟩ := densePrint_time d
  let render (b : ReplacementInput) : Bits :=
    let p := printInput b
    denseEncode p.arity (p.generators.map (denseCoefficients (max d 1)))
      (denseCoefficients (max d 1) p.query)
  have hprint (b : ReplacementInput) (hb : b.HasBoundedSides d) :
      print (withUnaryArity b) = render b := by
    simpa only [render, printInput, List.map_map, Function.comp_def] using hcode b hb
  have hrender (a : ReplacementInput) :
      render (compactInput a) =
        denseEncode (translate a).arity
          ((translate a).generators.map (denseCoefficients (max d 1)))
          (denseCoefficients (max d 1) (translate a).query) := by
    unfold render
    rw [printInput_compactInput]
  apply time_of_validated_printer d print render htime hnil hprint
  intro x
  cases hr : readReplacement x with
  | none => simp [denseOutput, hr]
  | some parsed =>
      obtain ⟨a, rest⟩ := parsed
      cases rest <;> simp [denseOutput, hr, hrender]

theorem sparse_reduction : SparseReduction := by
  intro d
  exact ⟨sparseOutput d, sparse_time d, sparse_correct d⟩

theorem dense_reduction : DenseReduction := by
  intro d
  exact ⟨denseOutput d, dense_time d, dense_correct d⟩

end JointGeometry.ReplacementReduction
