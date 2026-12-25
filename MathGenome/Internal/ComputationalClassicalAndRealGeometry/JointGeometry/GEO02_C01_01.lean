import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C01_01_Storage
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C01_01
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Polynomial.Degree.Support

namespace JointGeometry.GEO02.Arithmetic

open Specs.GEO02.Arithmetic
open scoped List BigOperators

universe u

abbrev mergeAdd := @Specs.GEO02.Arithmetic.mergeAdd
abbrev convolutionMul := @Specs.GEO02.Arithmetic.convolutionMul
abbrev negate := @Specs.GEO02.Arithmetic.negate
abbrev equal := @Specs.GEO02.Arithmetic.equal
abbrev coefficient := @Specs.GEO02.Arithmetic.coefficient
abbrev natDegree := Specs.GEO02.Arithmetic.natDegree
abbrev degree := Specs.GEO02.Arithmetic.degree
abbrev leadingCoefficient := @Specs.GEO02.Arithmetic.leadingCoefficient

variable {R : Type u} [CommRing R] {n : ℕ} {E : EffectiveRing R} {order : StorageOrder n}

open private zero_value sparse_nodup lookup_of_not_mem lookup_valid coeff_denote
  coeff_mem support_record less_asymm exponent_apply from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C01_01_Storage

private theorem coded_raw (s : SparseStorage n) (h : ∀ e ∈ s, E.toScalarCoding.Valid e.2) :
    (coded E s h).map Entry.raw = s := by
  rw [coded, List.map_map]
  exact List.attach_map_subtype_val s

private theorem add_value (a b : {c // E.toScalarCoding.Valid c}) :
    E.toScalarCoding.value (addCode E a b).val =
      E.toScalarCoding.value a.val + E.toScalarCoding.value b.val := by
  exact congrArg (fun o : Option R => o.getD 0)
    (E.add.run (a.val, b.val) ⟨a.property, b.property⟩).property

private theorem mul_value (a b : {c // E.toScalarCoding.Valid c}) :
    E.toScalarCoding.value (mulCode E a b).val =
      E.toScalarCoding.value a.val * E.toScalarCoding.value b.val := by
  exact congrArg (fun o : Option R => o.getD 0)
    (E.mul.run (a.val, b.val) ⟨a.property, b.property⟩).property

private theorem neg_value (a : {c // E.toScalarCoding.Valid c}) :
    E.toScalarCoding.value (negCode E a).val = -E.toScalarCoding.value a.val := by
  exact congrArg (fun o : Option R => o.getD 0) (E.neg.run a.val a.property).property

private theorem isZero_iff (a : {c // E.toScalarCoding.Valid c}) :
    isZero E a = true ↔ E.toScalarCoding.value a.val = 0 := by
  simpa only [isZero, zero_value E] using
    (E.equal.run (a.val, E.zeroCode) ⟨a.property, ⟨0, E.zero_correct⟩⟩).property

private theorem le_iff (a b : Entry E n) :
    storageLE order a b = true ↔ a.1 = b.1 ∨ order.less a.1 b.1 = true := by
  by_cases h : a.1 = b.1
  · simp [storageLE, h, order.irrefl]
  · rcases order.total h with hab | hba
    · simp [storageLE, hab, less_asymm order hab]
    · have hn := less_asymm order hba
      simp [storageLE, h, hba, hn]

private theorem le_trans (a b c : Entry E n) :
    storageLE order a b = true → storageLE order b c = true →
      storageLE order a c = true := by
  rw [le_iff, le_iff, le_iff]
  rintro (h | h) (k | k)
  · exact Or.inl (h.trans k)
  · exact Or.inr (h ▸ k)
  · exact Or.inr (k ▸ h)
  · exact Or.inr (order.trans h k)

private theorem le_total (a b : Entry E n) : (storageLE order a b || storageLE order b a) = true := by
  rw [Bool.or_eq_true, le_iff, le_iff]
  by_cases h : a.1 = b.1
  · exact Or.inl (Or.inl h)
  · exact (order.total h).imp Or.inr Or.inr

private noncomputable def term (a : Entry E n) : MvPolynomial (Fin n) R :=
  MvPolynomial.monomial (Exponent.toFinsupp a.1) (E.toScalarCoding.value a.2.val)

private noncomputable def terms (xs : List (Entry E n)) : MvPolynomial (Fin n) R :=
  (xs.map term).sum

private theorem terms_raw (xs : List (Entry E n)) :
    terms xs = SparseStorage.denote E.toScalarCoding (xs.map Entry.raw) := by
  simp only [terms, SparseStorage.denote, List.map_map, Function.comp_def, Entry.raw]
  rfl

private theorem terms_cons (a : Entry E n) (xs : List (Entry E n)) :
    terms (a :: xs) = term a + terms xs := rfl

private theorem terms_perm {xs ys : List (Entry E n)} (hp : xs.Perm ys) :
    terms xs = terms ys :=
  (hp.map term).sum_eq

private theorem terms_consNonzero (a : Entry E n) (xs : List (Entry E n)) :
    terms (consNonzero E a xs) = term a + terms xs := by
  by_cases h : isZero E a.2 = true
  · simp [consNonzero, h, term, (isZero_iff a.2).mp h]
  · simp [consNonzero, h, terms_cons]

private theorem terms_step (a : Entry E n) (xs : List (Entry E n)) :
    terms (normalizeStep E a xs) = term a + terms xs := by
  cases xs with
  | nil => exact terms_consNonzero _ _
  | cons b bs =>
    rw [normalizeStep]
    split
    · rename_i h
      rw [terms_consNonzero, terms_cons, ← add_assoc]
      congr 1
      simp only [term, add_value]
      rw [h, map_add]
    · exact terms_consNonzero _ _

private theorem terms_normalize (xs : List (Entry E n)) :
    terms (xs.foldr (normalizeStep E) []) = terms xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [List.foldr_cons, terms_step, ih, terms_cons]

private theorem consNonzero_properties (a : Entry E n) (xs : List (Entry E n))
    (horder : ∀ b ∈ xs, order.less a.1 b.1 = true)
    (hsort : xs.Pairwise fun b c => order.less b.1 c.1 = true)
    (hnz : ∀ b ∈ xs, E.toScalarCoding.value b.2.val ≠ 0) :
    let ys := consNonzero E a xs
    (ys.Pairwise fun b c => order.less b.1 c.1 = true) ∧
      (∀ b ∈ ys, E.toScalarCoding.value b.2.val ≠ 0) ∧
      ∀ b ∈ ys, b.1 = a.1 ∨ ∃ c ∈ xs, b.1 = c.1 := by
  by_cases h : isZero E a.2 = true
  · simp only [consNonzero, h, ite_true]
    exact ⟨hsort, hnz, fun b hb => Or.inr ⟨b, hb, rfl⟩⟩
  · simp only [consNonzero, h]
    refine ⟨List.pairwise_cons.mpr ⟨horder, hsort⟩, ?_, ?_⟩
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact fun he => h ((isZero_iff _).mpr he)
      · exact hnz b hb
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact Or.inl rfl
      · exact Or.inr ⟨b, hb, rfl⟩

private theorem normalize_properties (xs : List (Entry E n))
    (hsort : xs.Pairwise fun a b => storageLE order a b = true) :
    let ys := xs.foldr (normalizeStep E) []
    (ys.Pairwise fun a b => order.less a.1 b.1 = true) ∧
      (∀ a ∈ ys, E.toScalarCoding.value a.2.val ≠ 0) ∧
      ∀ a ∈ ys, ∃ b ∈ xs, a.1 = b.1 := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨ha, ht⟩ := List.pairwise_cons.mp hsort
    let ys := xs.foldr (normalizeStep E) []
    obtain ⟨hys, hnz, hkeys⟩ := ih ht
    have hle (b : Entry E n) (hb : b ∈ ys) : a.1 = b.1 ∨ order.less a.1 b.1 = true := by
      obtain ⟨c, hc, he⟩ := hkeys b hb
      simpa only [he] using (le_iff a c).mp (ha c hc)
    change ys.Pairwise (fun a b => order.less a.1 b.1 = true) at hys
    change (∀ b ∈ ys, E.toScalarCoding.value b.2.val ≠ 0) at hnz
    change (∀ b ∈ ys, ∃ c ∈ xs, b.1 = c.1) at hkeys
    change ((normalizeStep E a ys).Pairwise fun b c => order.less b.1 c.1 = true) ∧
      (∀ b ∈ normalizeStep E a ys, E.toScalarCoding.value b.2.val ≠ 0) ∧
      ∀ b ∈ normalizeStep E a ys, ∃ c ∈ a :: xs, b.1 = c.1
    cases eq : ys with
    | nil =>
      rw [normalizeStep]
      obtain ⟨hs, hn, hk⟩ := consNonzero_properties (order := order) a []
        (by simp) (by simp) (by simp)
      exact ⟨hs, hn, fun b hb => ⟨a, List.mem_cons_self, by simpa using hk b hb⟩⟩
    | cons b bs =>
      rw [normalizeStep]
      simp only [eq] at hys hnz hkeys hle
      have hs := List.pairwise_cons.mp hys
      have hn (c : Entry E n) (hc : c ∈ bs) := hnz c (List.mem_cons_of_mem b hc)
      split
      · rename_i he
        let ab : Entry E n := (a.1, addCode E a.2 b.2)
        obtain ⟨hs', hn', hk'⟩ := consNonzero_properties ab bs
          (fun c hc => by simpa only [ab, he] using hs.1 c hc) hs.2 hn
        refine ⟨hs', hn', fun c hc => ?_⟩
        rcases hk' c hc with h | ⟨d, hd, h⟩
        · exact ⟨a, List.mem_cons_self, h⟩
        · obtain ⟨e, he', h'⟩ := hkeys d (List.mem_cons_of_mem b hd)
          exact ⟨e, List.mem_cons_of_mem _ he', h.trans h'⟩
      · rename_i he
        have hab := (hle b List.mem_cons_self).resolve_left he
        have hfront (c : Entry E n) (hc : c ∈ b :: bs) : order.less a.1 c.1 = true := by
          rcases List.mem_cons.mp hc with rfl | hc
          · exact hab
          · exact order.trans hab (hs.1 c hc)
        obtain ⟨hs', hn', hk'⟩ := consNonzero_properties a (b :: bs) hfront
          hys hnz
        refine ⟨hs', hn', fun c hc => ?_⟩
        rcases hk' c hc with h | ⟨d, hd, h⟩
        · exact ⟨a, List.mem_cons_self, h⟩
        · obtain ⟨e, he', h'⟩ := hkeys d hd
          exact ⟨e, List.mem_cons_of_mem _ he', h.trans h'⟩

private theorem normalize_valid (xs : List (Entry E n))
    (hsort : xs.Pairwise fun a b => storageLE order a b = true) :
    SparseStorage.Valid E.toScalarCoding order ((xs.foldr (normalizeStep E) []).map Entry.raw) := by
  obtain ⟨hs, hn, _⟩ := normalize_properties xs hsort
  refine ⟨List.pairwise_map.mpr hs, ?_⟩
  intro a ha
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
  exact ⟨b.2.property, hn b hb⟩

private theorem coded_sorted {s : SparseStorage n} (hs : s.Valid E.toScalarCoding order) :
    (coded E s (fun e he => (hs.2 e he).1)).Pairwise
      (fun a b => storageLE order a b = true) := by
  have h := hs.1
  rw [← coded_raw (E := E) s (fun e he => (hs.2 e he).1), List.pairwise_map] at h
  exact h.imp (fun {a b} hab => (le_iff a b).mpr (Or.inr hab))

theorem mergeAddExact : Specs.GEO02.Arithmetic.mergeAddExact.{u} := by
  intro R _ n E order s t hs ht
  let xs := coded E s (fun e he => (hs.2 e he).1)
  let ys := coded E t (fun e he => (ht.2 e he).1)
  let zs := xs.merge ys (storageLE order)
  have hsort : zs.Pairwise (fun a b => storageLE order a b = true) :=
    List.pairwise_merge le_trans le_total xs ys (coded_sorted hs) (coded_sorted ht)
  change SparseStorage.Valid E.toScalarCoding order ((zs.foldr (normalizeStep E) []).map Entry.raw) ∧ _
  refine ⟨normalize_valid zs hsort, ?_⟩
  change SparseStorage.denote E.toScalarCoding ((zs.foldr (normalizeStep E) []).map Entry.raw) = _
  rw [← terms_raw, terms_normalize, terms_perm (List.merge_perm_append (storageLE order))]
  simp only [terms, List.map_append, List.sum_append]
  change terms xs + terms ys = _
  rw [terms_raw, terms_raw, coded_raw, coded_raw]

private theorem exponent_add (a b : Exponent n) :
    Exponent.toFinsupp (a + b) = Exponent.toFinsupp a + Exponent.toFinsupp b := by
  ext i
  simp [exponent_apply]

private theorem term_mul (a b : Entry E n) :
    term (a.1 + b.1, mulCode E a.2 b.2) = term a * term b := by
  simp only [term, mul_value, exponent_add, MvPolynomial.monomial_mul_monomial]

private theorem terms_products (xs ys : List (Entry E n)) :
    terms (xs.flatMap fun a => ys.map fun b => (a.1 + b.1, mulCode E a.2 b.2)) =
      terms xs * terms ys := by
  induction xs with
  | nil => simp [terms]
  | cons a xs ih =>
    simp only [List.flatMap_cons, terms, List.map_append, List.sum_append] at ih ⊢
    rw [ih, List.map_cons, List.sum_cons, add_mul]
    congr 1
    simp only [List.map_map, Function.comp_def, term_mul]
    clear ih
    induction ys with
    | nil => simp
    | cons b bs ih => simp [ih, mul_add]

theorem convolutionMulExact : Specs.GEO02.Arithmetic.convolutionMulExact.{u} := by
  intro R _ n E order s t hs ht
  let xs := coded E s (fun e he => (hs.2 e he).1)
  let ys := coded E t (fun e he => (ht.2 e he).1)
  let products := xs.flatMap fun a => ys.map fun b => (a.1 + b.1, mulCode E a.2 b.2)
  let zs := products.mergeSort (storageLE order)
  have hsort : zs.Pairwise (fun a b => storageLE order a b = true) :=
    List.pairwise_mergeSort le_trans le_total products
  change SparseStorage.Valid E.toScalarCoding order ((zs.foldr (normalizeStep E) []).map Entry.raw) ∧ _
  refine ⟨normalize_valid zs hsort, ?_⟩
  change SparseStorage.denote E.toScalarCoding ((zs.foldr (normalizeStep E) []).map Entry.raw) = _
  rw [← terms_raw, terms_normalize, terms_perm (List.mergeSort_perm products (storageLE order))]
  rw [terms_products, terms_raw, terms_raw, coded_raw, coded_raw]

private def negEntry (a : Entry E n) : Entry E n :=
  (a.1, negCode E a.2)

private theorem terms_neg (xs : List (Entry E n)) :
    terms (xs.map negEntry) = -terms xs := by
  induction xs with
  | nil => simp [terms]
  | cons a xs ih =>
    rw [List.map_cons, terms_cons, terms_cons, ih]
    simp [term, negEntry, neg_value, add_comm]

theorem negateExact : Specs.GEO02.Arithmetic.negateExact.{u} := by
  intro R _ n E order s hs
  let xs := coded E s (fun e he => (hs.2 e he).1)
  let ys := xs.map negEntry
  have hmap : ys.map Entry.raw = Specs.GEO02.Arithmetic.negate E order s hs := by
    change (xs.map negEntry).map Entry.raw = _
    rw [List.map_map]
    rfl
  dsimp only
  rw [← hmap]
  -- The same exponent order is retained, and negation preserves nonzero values.
  change SparseStorage.Valid E.toScalarCoding order (ys.map Entry.raw) ∧
    SparseStorage.denote E.toScalarCoding (ys.map Entry.raw) = -s.denote E.toScalarCoding
  constructor
  · have hpair := hs.1
    rw [← coded_raw (E := E) s (fun e he => (hs.2 e he).1), List.pairwise_map] at hpair
    refine ⟨List.pairwise_map.mpr (List.pairwise_map.mpr hpair), ?_⟩
    intro e he
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    have hb' : b.raw ∈ s := by
      rw [← coded_raw (E := E) s (fun e he => (hs.2 e he).1)]
      exact List.mem_map_of_mem hb
    exact ⟨(negCode E b.2).property, by
      change E.toScalarCoding.value (negCode E b.2).val ≠ 0
      rw [neg_value, neg_ne_zero]
      exact (hs.2 _ hb').2⟩
  · rw [← terms_raw]
    change terms (xs.map negEntry) = _
    rw [terms_neg, terms_raw, coded_raw]

theorem coefficientExact : Specs.GEO02.Arithmetic.coefficientExact.{u} := by
  intro R _ n E order s a hs
  exact ⟨lookup_valid E a (fun e he => (hs.2 e he).1), (coeff_denote E a (sparse_nodup hs)).symm⟩

private def decoded (E : EffectiveRing R) (a : Exponent n × ℕ) : Exponent n × R :=
  (a.1, E.toScalarCoding.value a.2)

private theorem equalEntries_iff (xs ys : List (Entry E n)) :
    equalEntries E xs ys = true ↔
      xs.map (decoded E ∘ Entry.raw) = ys.map (decoded E ∘ Entry.raw) := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [equalEntries]
  | cons a xs ih =>
    cases ys with
    | nil => simp [equalEntries]
    | cons b ys =>
      have h := (E.equal.run (a.2.val, b.2.val) ⟨a.2.property, b.2.property⟩).property
      simp only [equalEntries, Bool.and_eq_true, decide_eq_true_eq, h, ih, List.map_cons,
        List.cons.injEq, Function.comp_apply, decoded, Entry.raw, Prod.mk.injEq]

theorem equalExact : Specs.GEO02.Arithmetic.equalExact.{u} := by
  intro R _ n E order s t hs ht
  unfold Specs.GEO02.Arithmetic.equal
  rw [equalEntries_iff, ← List.map_map, ← List.map_map, coded_raw, coded_raw]
  constructor
  · intro h
    have h' := congrArg (fun l : List (Exponent n × R) =>
      (l.map fun a => MvPolynomial.monomial (Exponent.toFinsupp a.1) a.2).sum) h
    simpa only [List.map_map, SparseStorage.denote, decoded, Function.comp_def] using h'
  · exact JointGeometry.GEO02.Storage.sparseEquivalent_of_denote_eq E order hs ht

private theorem univariate_exponent (k : ℕ) :
    Exponent.toFinsupp (fun _ : Fin 1 => k) = Finsupp.single default k := by
  apply Finsupp.ext
  intro i
  rw [exponent_apply, Subsingleton.elim i default, Finsupp.single_eq_same]

private theorem univariate_coefficient (E : EffectiveRing R) (order : StorageOrder 1)
    (s : SparseStorage 1) (hs : s.Valid E.toScalarCoding order) (k : ℕ) :
    E.toScalarCoding.value (coefficient E (fun _ => k) s) =
      (s.denoteUnivariate E.toScalarCoding).coeff k := by
  simpa only [SparseStorage.denoteUnivariate, MvPolynomial.coeff_uniqueAlgEquiv,
    univariate_exponent] using (coefficientExact E order s (fun _ => k) hs).2

theorem univariateExact : Specs.GEO02.Arithmetic.univariateExact.{u} := by
  intro R _ E order s t hs ht
  refine ⟨?_, ?_, ?_, ?_, univariate_coefficient E order s hs⟩
  · simp only [SparseStorage.denoteUnivariate, (mergeAddExact E order s t hs ht).2, map_add]
  · simp only [SparseStorage.denoteUnivariate, (convolutionMulExact E order s t hs ht).2, map_mul]
  · simp only [SparseStorage.denoteUnivariate, (negateExact E order s hs).2, map_neg]
  · rw [equalExact E order s t hs ht]
    exact (MvPolynomial.uniqueAlgEquiv R (Fin 1)).injective.eq_iff.symm

private theorem natDegree_le_iff (s : SparseStorage 1) (m : ℕ) :
    natDegree s ≤ m ↔ ∀ a ∈ s, a.1 0 ≤ m := by
  induction s with
  | nil => simp [natDegree, Specs.GEO02.Arithmetic.natDegree]
  | cons a s ih =>
    change max (a.1 0) (natDegree s) ≤ m ↔ _
    simp [ih]

private theorem univariate_support (E : EffectiveRing R) (order : StorageOrder 1)
    (s : SparseStorage 1) (hs : s.Valid E.toScalarCoding order) (k : ℕ) :
    k ∈ (s.denoteUnivariate E.toScalarCoding).support ↔ ∃ a ∈ s, a.1 0 = k := by
  simp only [Polynomial.mem_support_iff,
    SparseStorage.denoteUnivariate, MvPolynomial.coeff_uniqueAlgEquiv]
  rw [← univariate_exponent, ← MvPolynomial.mem_support_iff]
  constructor
  · intro hk
    obtain ⟨a, ha, he, _⟩ := support_record E (sparse_nodup hs) hk
    exact ⟨a, ha, congrFun (Exponent.toFinsupp.injective he) 0⟩
  · rintro ⟨a, ha, he⟩
    have h : a.1 = fun _ : Fin 1 => k := funext fun i => by
      rw [Subsingleton.elim i 0]
      exact he
    rw [← h, MvPolynomial.mem_support_iff, coeff_mem E (sparse_nodup hs) ha]
    exact (hs.2 a ha).2

theorem univariateDegreeExact : Specs.GEO02.Arithmetic.univariateDegreeExact.{u} := by
  intro R _ E order s hs
  let p := s.denoteUnivariate E.toScalarCoding
  have hnat : natDegree s = p.natDegree := by
    apply le_antisymm
    · apply (natDegree_le_iff s p.natDegree).mpr
      intro a ha
      exact Polynomial.le_natDegree_of_mem_supp _ ((univariate_support E order s hs _).mpr ⟨a, ha, rfl⟩)
    · by_cases hp : p = 0
      · simp [hp]
      · obtain ⟨a, ha, he⟩ := (univariate_support E order s hs _).mp
          (Polynomial.natDegree_mem_support_of_nonzero hp)
        exact he ▸ (natDegree_le_iff s (natDegree s)).mp le_rfl a ha
  have hdegree : degree s = p.degree := by
    cases s with
    | nil => simp [degree, Specs.GEO02.Arithmetic.degree, p, SparseStorage.denoteUnivariate,
        SparseStorage.denote]
    | cons a as =>
      have hp : p ≠ 0 := by
        have hm : a.1 0 ∈ p.support := (univariate_support E order (a :: as) hs _).mpr
          ⟨a, List.mem_cons_self, rfl⟩
        exact fun h => by simp [h] at hm
      rw [Polynomial.degree_eq_natDegree hp, ← hnat]
      rfl
  refine ⟨hnat, hdegree, (coefficientExact E order s _ hs).1, ?_⟩
  change E.toScalarCoding.value (coefficient E (fun _ => natDegree s) s) = p.leadingCoeff
  rw [univariate_coefficient E order s hs, ← Polynomial.coeff_natDegree, hnat]

theorem canonicalAndArithmetic : Specs.GEO02.Arithmetic.canonicalAndArithmetic.{u} :=
  ⟨JointGeometry.GEO02.Storage.sparseCanonical, JointGeometry.GEO02.Storage.denseCanonical,
    JointGeometry.GEO02.Storage.minimalBox, JointGeometry.GEO02.Storage.sparseToDenseExact,
    JointGeometry.GEO02.Storage.denseToSparseExact, JointGeometry.GEO02.Storage.conversionsInverse,
    mergeAddExact, convolutionMulExact⟩

end JointGeometry.GEO02.Arithmetic
