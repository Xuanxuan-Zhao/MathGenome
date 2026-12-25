import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_PolynomialDefs
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C01_01_Storage
import Mathlib.Data.List.Sort

namespace JointGeometry.GEO02.Storage

open Specs.GEO02.Storage
open scoped List

variable {R : Type*} [CommRing R] {n : ℕ}

private theorem zero_value (E : EffectiveRing R) :
    E.toScalarCoding.value E.zeroCode = 0 := by
  simp [ScalarCoding.value, E.zero_correct]

private theorem sparse_nodup {C : ScalarCoding R} {order : StorageOrder n}
    {s : SparseStorage n} (h : s.Valid C order) : (s.map Prod.fst).Nodup := by
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
  exact h.1.imp fun hab he => by simp [he, order.irrefl] at hab

private theorem box_nodup (b : Exponent n) : (boxExponents b).Nodup := by
  rw [List.nodup_iff_pairwise_ne]
  exact (boxExponents_pairwise_lex b).imp fun hab he => by
    exact (lt_irrefl _ : ¬ _ < _) (he ▸ hab)

private theorem dense_nodup (b : Exponent n) {cs : List ℕ}
    (h : cs.length = (boxExponents b).length) :
    (((boxExponents b).zip cs).map Prod.fst).Nodup := by
  rw [List.map_fst_zip h.ge]
  exact box_nodup b

private theorem lookup_of_mem (z : ℕ) {s : SparseStorage n} (hs : (s.map Prod.fst).Nodup)
    {e : Exponent n × ℕ} (he : e ∈ s) : coefficientCode z e.1 s = e.2 := by
  induction s with
  | nil => simp at he
  | cons a s ih =>
    rw [List.map_cons, List.nodup_cons] at hs
    rcases List.mem_cons.mp he with rfl | he
    · simp [coefficientCode]
    · have hne : e.1 ≠ a.1 := fun eq => hs.1 (eq ▸ List.mem_map_of_mem he)
      simp [coefficientCode, hne, ih hs.2 he]

private theorem lookup_of_not_mem (z : ℕ) (a : Exponent n) {s : SparseStorage n}
    (ha : a ∉ s.map Prod.fst) : coefficientCode z a s = z := by
  induction s with
  | nil => rfl
  | cons e s ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at ha
    simp [coefficientCode, ha.1, ih ha.2]

private theorem lookup_valid (E : EffectiveRing R) (a : Exponent n) {s : SparseStorage n}
    (hs : ∀ e ∈ s, E.toScalarCoding.Valid e.2) :
    E.toScalarCoding.Valid (coefficientCode E.zeroCode a s) := by
  induction s with
  | nil => exact ⟨0, E.zero_correct⟩
  | cons e s ih =>
    by_cases he : a = e.1
    · simpa [coefficientCode, he] using hs e (by simp)
    · simpa [coefficientCode, he] using ih (fun x hx => hs x (List.mem_cons_of_mem _ hx))

private theorem coeff_denote (E : EffectiveRing R) (a : Exponent n) {s : SparseStorage n}
    (hs : (s.map Prod.fst).Nodup) :
    (s.denote E.toScalarCoding).coeff (Exponent.toFinsupp a) =
      E.toScalarCoding.value (coefficientCode E.zeroCode a s) := by
  induction s with
  | nil => simp [SparseStorage.denote, coefficientCode, zero_value]
  | cons e s ih =>
    rw [List.map_cons, List.nodup_cons] at hs
    change (MvPolynomial.monomial (Exponent.toFinsupp e.1) (E.toScalarCoding.value e.2) +
          SparseStorage.denote E.toScalarCoding s).coeff (Exponent.toFinsupp a) = _
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih hs.2, MvPolynomial.coeff_monomial]
    by_cases he : a = e.1
    · subst a
      simp [coefficientCode, lookup_of_not_mem _ _ hs.1, zero_value]
    · simp [coefficientCode, he, Ne.symm he]

private theorem coeff_mem (E : EffectiveRing R) {s : SparseStorage n} {e : Exponent n × ℕ}
    (hs : (s.map Prod.fst).Nodup) (he : e ∈ s) :
    (s.denote E.toScalarCoding).coeff (Exponent.toFinsupp e.1) =
      E.toScalarCoding.value e.2 := by
  rw [coeff_denote E _ hs, lookup_of_mem _ hs he]

private theorem support_record (E : EffectiveRing R) {s : SparseStorage n}
    (hs : (s.map Prod.fst).Nodup) {a : Fin n →₀ ℕ} (ha : a ∈ (s.denote E.toScalarCoding).support) :
    ∃ e ∈ s, Exponent.toFinsupp e.1 = a ∧ E.toScalarCoding.value e.2 ≠ 0 := by
  let v := Exponent.toFinsupp.symm a
  have hv : Exponent.toFinsupp v = a := Equiv.apply_symm_apply _ _
  have hne := MvPolynomial.mem_support_iff.mp ha
  rw [← hv, coeff_denote E _ hs] at hne
  have hm : v ∈ s.map Prod.fst := by
    by_contra h
    exact hne (by rw [lookup_of_not_mem _ _ h, zero_value])
  obtain ⟨e, he, heq⟩ := List.mem_map.mp hm
  refine ⟨e, he, heq ▸ hv, ?_⟩
  rw [← lookup_of_mem E.zeroCode hs he, heq]
  exact hne

private theorem record_support (E : EffectiveRing R) {s : SparseStorage n} {e : Exponent n × ℕ}
    (hs : (s.map Prod.fst).Nodup) (he : e ∈ s) (hn : E.toScalarCoding.value e.2 ≠ 0) :
    Exponent.toFinsupp e.1 ∈ (s.denote E.toScalarCoding).support := by
  rwa [MvPolynomial.mem_support_iff, coeff_mem E hs he]

private theorem exponent_apply (a : Exponent n) (i : Fin n) :
    Exponent.toFinsupp a i = a i := by
  simp [Exponent.toFinsupp]

private theorem bound_le_iff (s : SparseStorage n) (b : Exponent n) :
    (∀ i, boundingExponent s i ≤ b i) ↔ ∀ e ∈ s, ∀ i, e.1 i ≤ b i := by
  induction s with
  | nil => simp [boundingExponent]
  | cons e s ih =>
    simp only [boundingExponent, max_le_iff, List.forall_mem_cons, ← ih, forall_and]

private theorem bound_attained (e : Exponent n × ℕ) (s : SparseStorage n) (i : Fin n) :
    ∃ x ∈ e :: s, x.1 i = boundingExponent (e :: s) i := by
  induction s generalizing e with
  | nil => exact ⟨e, by simp, by simp [boundingExponent]⟩
  | cons a s ih =>
    rcases le_total (boundingExponent (a :: s) i) (e.1 i) with h | h
    · exact ⟨e, by simp, (max_eq_left h).symm⟩
    · obtain ⟨x, hx, heq⟩ := ih a
      exact ⟨x, List.mem_cons_of_mem _ hx, heq.trans (max_eq_right h).symm⟩

theorem minimalBox : Specs.GEO02.Storage.minimalBox := by
  intro R inst n E b cs d hd
  let s : SparseStorage n := (boxExponents b).zip cs
  have hs := dense_nodup b hd.1
  change s.denote E.toScalarCoding ≠ 0 ∧ _ ∧ _ ∧ _
  have hface : ∀ i, ∃ a ∈ (s.denote E.toScalarCoding).support, a i = b i := by
    intro i
    obtain ⟨e, he, hi, hn⟩ := hd.2.2.2 i
    exact ⟨_, record_support E hs he hn, (exponent_apply e.1 i).trans hi⟩
  refine ⟨?_, ?_, hface, ?_⟩
  · obtain ⟨c, hc, hn⟩ := hd.2.2.1
    have hm : c ∈ s.map Prod.snd := by rwa [List.map_snd_zip hd.1.le]
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
    have h : Exponent.toFinsupp e.1 ∈ (s.denote E.toScalarCoding).support :=
      record_support E hs he hn
    intro hzero
    rw [hzero] at h
    simp at h
  · intro a ha i
    obtain ⟨e, he, rfl, _⟩ := support_record E hs ha
    rw [exponent_apply]
    exact (mem_boxExponents _ _).mp (List.of_mem_zip he).1 i
  · intro b' hb' i
    obtain ⟨a, ha, hi⟩ := hface i
    exact hi ▸ hb' a ha i


private theorem zip_fill {α β : Type*} (xs : List α) (f : α → β) :
    xs.zip (xs.map f) = xs.map (fun x => (x, f x)) := by
  simpa only [List.map_id, id_eq] using (List.zip_map' (l := xs) (f := id) (g := f))

private theorem sparseToDense_of_nodup (E : EffectiveRing R) (s : SparseStorage n)
    (hn : (s.map Prod.fst).Nodup)
    (hs : ∀ e ∈ s, E.toScalarCoding.Valid e.2 ∧ E.toScalarCoding.value e.2 ≠ 0) :
    (sparseToDense E s).Valid E.toScalarCoding ∧
      (sparseToDense E s).denote E.toScalarCoding = s.denote E.toScalarCoding := by
  cases s with
  | nil => exact ⟨trivial, rfl⟩
  | cons e rest =>
    let s : SparseStorage n := e :: rest
    let b := boundingExponent s
    let f := fun a => coefficientCode E.zeroCode a s
    let cs := (boxExponents b).map f
    have hlen : cs.length = (boxExponents b).length := List.length_map _
    have hnd : (s.map Prod.fst).Nodup := hn
    have hbox : ∀ x ∈ s, x.1 ∈ boxExponents b := fun x hx =>
      (mem_boxExponents _ _).mpr ((bound_le_iff s b).mp (fun _ => le_rfl) x hx)
    have hzip : ∀ a ∈ boxExponents b, (a, f a) ∈ (boxExponents b).zip cs := by
      intro a ha
      change (a, f a) ∈ (boxExponents b).zip ((boxExponents b).map f)
      rw [zip_fill]
      exact List.mem_map_of_mem ha
    refine ⟨⟨hlen, ?_, ?_, ?_⟩, ?_⟩
    · intro c hc
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hc
      exact lookup_valid E a (fun x hx => (hs x hx).1)
    · have he : e ∈ s := List.mem_cons_self
      exact ⟨f e.1, List.mem_map_of_mem (hbox e he), by
        change E.toScalarCoding.value (coefficientCode E.zeroCode e.1 s) ≠ 0
        rw [lookup_of_mem _ hnd he]
        exact (hs e he).2⟩
    · intro i
      obtain ⟨x, hx, hi⟩ := bound_attained e rest i
      refine ⟨(x.1, f x.1), hzip _ (hbox x hx), hi, ?_⟩
      change E.toScalarCoding.value (coefficientCode E.zeroCode x.1 s) ≠ 0
      rw [lookup_of_mem _ hnd hx]
      exact (hs x hx).2
    · change SparseStorage.denote E.toScalarCoding ((boxExponents b).zip cs) =
        s.denote E.toScalarCoding
      apply MvPolynomial.ext
      intro a
      let v := Exponent.toFinsupp.symm a
      rw [← Exponent.toFinsupp.apply_symm_apply a]
      change _ = (s.denote E.toScalarCoding).coeff (Exponent.toFinsupp v)
      rw [coeff_denote E v hnd]
      have hz := dense_nodup b hlen
      by_cases hv : v ∈ boxExponents b
      · exact coeff_mem E hz (hzip v hv)
      · have ha : v ∉ s.map Prod.fst := by
          intro h
          obtain ⟨x, hx, heq⟩ := List.mem_map.mp h
          exact hv (heq ▸ hbox x hx)
        rw [coeff_denote E v hz, lookup_of_not_mem _ _ ha,
          lookup_of_not_mem _ _ (by rwa [List.map_fst_zip hlen.ge])]

theorem sparseToDenseExact : Specs.GEO02.Storage.sparseToDenseExact := by
  intro R inst n E order s hs
  exact sparseToDense_of_nodup E s (sparse_nodup hs) hs.2

private theorem less_asymm (order : StorageOrder n) {a b : Exponent n}
    (h : order.less a b = true) : order.less b a = false := by
  cases h' : order.less b a
  · rfl
  · have hh := order.trans h h'
    simp [order.irrefl] at hh

private theorem sort_pairwise (order : StorageOrder n) (s : SparseStorage n)
    (hs : (s.map Prod.fst).Nodup) :
    (s.mergeSort fun a b => !order.less b.1 a.1).Pairwise
      (fun a b => order.less a.1 b.1 = true) := by
  let le : (Exponent n × ℕ) → (Exponent n × ℕ) → Bool := fun a b => !order.less b.1 a.1
  have hle : (s.mergeSort le).Pairwise (fun a b => le a b = true) := by
    apply List.pairwise_mergeSort
    · intro a b c hab hbc
      simp only [le, Bool.not_eq_true'] at hab hbc ⊢
      cases hca : order.less c.1 a.1
      · rfl
      · by_cases hcb : b.1 = c.1
        · simp [hcb, hca] at hab
        · rcases order.total hcb with h | h
          · have hba := order.trans h hca
            simp [hba] at hab
          · simp [h] at hbc
    · intro a b
      by_cases hab : order.less a.1 b.1 = true
      · simp [le, less_asymm order hab]
      · simp [le, Bool.eq_false_iff.mpr hab]
  have hn := ((List.mergeSort_perm s le).map Prod.fst).nodup_iff.mpr hs
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map] at hn
  exact (hle.and hn).imp fun {a b} ⟨h, hne⟩ => by
    rcases order.total hne with hh | hh
    · exact hh
    · simp [le, hh] at h

private theorem denseToSparse_some (E : EffectiveRing R) (order : StorageOrder n)
    (b : Exponent n) (cs : List ℕ)
    (hd : DenseStorage.Valid E.toScalarCoding (some (b, cs))) :
    let entries := (boxExponents b).zip cs
    let out := denseToSparse E order (some (b, cs)) hd
    (out.map Prod.fst).Nodup ∧
      out.Pairwise (fun a b => order.less a.1 b.1 = true) ∧
      ∀ e, e ∈ out ↔ e ∈ entries ∧ E.toScalarCoding.value e.2 ≠ 0 := by
  intro entries out
  let keep : { e // e ∈ entries } → Bool := fun e =>
    !(E.equal.run (e.val.2, E.zeroCode)
      ⟨hd.2.1 _ (List.of_mem_zip e.property).2, ⟨0, E.zero_correct⟩⟩).val
  let sub := (entries.attach.filter keep).map Subtype.val
  let le : (Exponent n × ℕ) → (Exponent n × ℕ) → Bool := fun a b => !order.less b.1 a.1
  have hkeep (e : {e // e ∈ entries}) : keep e = true ↔ E.toScalarCoding.value e.val.2 ≠ 0 := by
    have h := (E.equal.run (e.val.2, E.zeroCode)
      ⟨hd.2.1 _ (List.of_mem_zip e.property).2, ⟨0, E.zero_correct⟩⟩).property
    change (_ = true ↔ E.toScalarCoding.value e.val.2 = E.toScalarCoding.value E.zeroCode) at h
    simp only [keep, Bool.not_eq_true', Bool.eq_false_iff]
    exact not_congr (h.trans (by rw [zero_value]))
  have hsub : sub <+ entries := by
    simpa only [List.attach_map_subtype_val] using
      (List.filter_sublist (p := keep) (l := entries.attach)).map Subtype.val
  have hn := List.Nodup.sublist (hsub.map Prod.fst) (dense_nodup b hd.1)
  have hout : out = sub.mergeSort le := rfl
  rw [hout]
  refine ⟨((List.mergeSort_perm sub le).map Prod.fst).nodup_iff.mpr hn,
    sort_pairwise order sub hn, ?_⟩
  intro e
  rw [List.mem_mergeSort]
  constructor
  · intro he
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
    exact ⟨x.property, (hkeep x).mp (List.mem_filter.mp hx).2⟩
  · rintro ⟨he, hn⟩
    exact List.mem_map.mpr ⟨⟨e, he⟩, List.mem_filter.mpr
      ⟨List.mem_attach _ _, (hkeep _).mpr hn⟩, rfl⟩

theorem denseToSparseExact : Specs.GEO02.Storage.denseToSparseExact := by
  intro R inst n E order d hd
  cases d with
  | none => exact ⟨⟨List.Pairwise.nil, by simp [denseToSparse]⟩, rfl⟩
  | some data =>
    obtain ⟨b, cs⟩ := data
    obtain ⟨hn, hord, hm⟩ := denseToSparse_some E order b cs hd
    let out := denseToSparse E order (some (b, cs)) hd
    let raw : SparseStorage n := (boxExponents b).zip cs
    have hraw : (raw.map Prod.fst).Nodup := dense_nodup b hd.1
    change SparseStorage.Valid E.toScalarCoding order out ∧
      SparseStorage.denote E.toScalarCoding out = raw.denote E.toScalarCoding
    refine ⟨⟨hord, ?_⟩, ?_⟩
    · intro e he
      obtain ⟨he', hne⟩ := (hm e).mp he
      exact ⟨hd.2.1 _ (List.of_mem_zip he').2, hne⟩
    · apply MvPolynomial.ext
      intro a
      by_cases ha : a ∈ (raw.denote E.toScalarCoding).support
      · obtain ⟨e, he, rfl, hne⟩ := support_record E hraw ha
        rw [coeff_mem E hn ((hm e).mpr ⟨he, hne⟩), coeff_mem E hraw he]
      · rw [MvPolynomial.notMem_support_iff.mp ha]
        apply MvPolynomial.notMem_support_iff.mp
        intro ha'
        obtain ⟨e, he, rfl, hne⟩ := support_record E hn ha'
        exact ha (record_support E hraw ((hm e).mp he).1 hne)


private def decodeRecord (C : ScalarCoding R) (e : Exponent n × ℕ) : Exponent n × R :=
  (e.1, C.value e.2)

private theorem decoded_subset (E : EffectiveRing R) {s t : SparseStorage n}
    (hs : (s.map Prod.fst).Nodup) (ht : (t.map Prod.fst).Nodup)
    (hden : s.denote E.toScalarCoding = t.denote E.toScalarCoding)
    (hkeys : s.map Prod.fst ⊆ t.map Prod.fst) :
    s.map (decodeRecord E.toScalarCoding) ⊆ t.map (decodeRecord E.toScalarCoding) := by
  intro x hx
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
  obtain ⟨f, hf, heq⟩ := List.mem_map.mp (hkeys (List.mem_map_of_mem he))
  have hc := coeff_mem E ht hf
  rw [heq, ← hden, coeff_mem E hs he] at hc
  exact List.mem_map.mpr ⟨f, hf, Prod.ext heq hc.symm⟩

private theorem sparse_keys_subset (E : EffectiveRing R) {order : StorageOrder n}
    {s t : SparseStorage n} (hs : s.Valid E.toScalarCoding order)
    (ht : t.Valid E.toScalarCoding order)
    (hden : s.denote E.toScalarCoding = t.denote E.toScalarCoding) :
    s.map Prod.fst ⊆ t.map Prod.fst := by
  intro x hx
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
  have h := record_support E (sparse_nodup hs) he (hs.2 e he).2
  rw [hden] at h
  obtain ⟨f, hf, heq, _⟩ := support_record E (sparse_nodup ht) h
  exact List.mem_map.mpr ⟨f, hf, Exponent.toFinsupp.injective heq⟩

theorem sparseEquivalent_of_denote_eq (E : EffectiveRing R) (order : StorageOrder n)
    {s t : SparseStorage n} (hs : s.Valid E.toScalarCoding order)
    (ht : t.Valid E.toScalarCoding order)
    (hden : s.denote E.toScalarCoding = t.denote E.toScalarCoding) :
    s.Equivalent E.toScalarCoding t := by
  let rel : (Exponent n × R) → (Exponent n × R) → Prop :=
    fun a b => order.less a.1 b.1 = true
  let : Std.Irrefl rel := ⟨fun x h => Bool.false_ne_true ((order.irrefl x.1).symm.trans h)⟩
  let : Std.Antisymm rel := ⟨fun _ _ h h' => Bool.false_ne_true
    ((less_asymm order h).symm.trans h') |>.elim⟩
  have hs' : (s.map (decodeRecord E.toScalarCoding)).Pairwise rel :=
    List.pairwise_map.mpr hs.1
  have ht' : (t.map (decodeRecord E.toScalarCoding)).Pairwise rel :=
    List.pairwise_map.mpr ht.1
  exact List.Subset.antisymm_of_pairwise hs' ht'
    (decoded_subset E (sparse_nodup hs) (sparse_nodup ht) hden (sparse_keys_subset E hs ht hden))
    (decoded_subset E (sparse_nodup ht) (sparse_nodup hs) hden.symm
      (sparse_keys_subset E ht hs hden.symm))

private theorem coded_support (E : EffectiveRing R) (p : MvPolynomial (Fin n) R) :
    ∃ s : SparseStorage n, (s.map Prod.fst).Nodup ∧
      (∀ e ∈ s, E.toScalarCoding.Valid e.2 ∧ E.toScalarCoding.value e.2 ≠ 0) ∧
      s.denote E.toScalarCoding = p := by
  classical
  let chooseCode := fun a => Classical.choose (E.toScalarCoding.covers (p.coeff a))
  have hcode (a : Fin n →₀ ℕ) : E.toScalarCoding.decode (chooseCode a) = some (p.coeff a) :=
    Classical.choose_spec (E.toScalarCoding.covers _)
  let make := fun a => (Exponent.toFinsupp.symm a, chooseCode a)
  let s : SparseStorage n := p.support.toList.map make
  have hs : (s.map Prod.fst).Nodup := by
    change ((p.support.toList.map make).map Prod.fst).Nodup
    rw [List.map_map]
    exact p.support.nodup_toList.map Exponent.toFinsupp.symm.injective
  have hmem (e : Exponent n × ℕ) : e ∈ s ↔ ∃ a ∈ p.support, make a = e := by
    simp only [s, List.mem_map, Finset.mem_toList]
  refine ⟨s, hs, ?_, ?_⟩
  · intro e he
    obtain ⟨a, ha, rfl⟩ := (hmem e).mp he
    exact ⟨⟨_, hcode a⟩, by
      simpa [make, ScalarCoding.value, hcode a] using MvPolynomial.mem_support_iff.mp ha⟩
  · apply MvPolynomial.ext
    intro a
    by_cases ha : a ∈ p.support
    · have hm := coeff_mem E hs ((hmem (make a)).mpr ⟨a, ha, rfl⟩)
      simpa [make, ScalarCoding.value, hcode a] using hm
    · rw [MvPolynomial.notMem_support_iff.mp ha]
      apply MvPolynomial.notMem_support_iff.mp
      intro h
      obtain ⟨e, he, heq, _⟩ := support_record E hs h
      obtain ⟨b, hb, rfl⟩ := (hmem e).mp he
      have : b = a := (Exponent.toFinsupp.apply_symm_apply b).symm.trans heq
      exact ha (this ▸ hb)

private theorem sparse_exists (E : EffectiveRing R) (order : StorageOrder n)
    (p : MvPolynomial (Fin n) R) :
    ∃ s : SparseStorage n, s.Valid E.toScalarCoding order ∧ s.denote E.toScalarCoding = p := by
  obtain ⟨s, hn, hc, he⟩ := coded_support E p
  refine ⟨s.mergeSort (fun a b => !order.less b.1 a.1),
    ⟨sort_pairwise order s hn, fun e h => hc e (List.mem_mergeSort.mp h)⟩, ?_⟩
  exact ((List.mergeSort_perm s _).map _).sum_eq.trans he

theorem sparseCanonical : Specs.GEO02.Storage.sparseCanonical := by
  intro R inst n E order p
  obtain ⟨s, hs, hd⟩ := sparse_exists E order p
  exact ⟨s, hs, hd, fun t ht htden => sparseEquivalent_of_denote_eq E order hs ht (hd.trans htden.symm)⟩

private theorem dense_same_box (E : EffectiveRing R) (b : Exponent n) (cs ds : List ℕ)
    (hc : DenseStorage.Valid E.toScalarCoding (some (b, cs)))
    (hd : DenseStorage.Valid E.toScalarCoding (some (b, ds)))
    (he : DenseStorage.denote E.toScalarCoding (some (b, cs)) =
      DenseStorage.denote E.toScalarCoding (some (b, ds))) :
    cs.map E.toScalarCoding.value = ds.map E.toScalarCoding.value := by
  let xs := boxExponents b
  let s : SparseStorage n := xs.zip cs
  let t : SparseStorage n := xs.zip ds
  have hsf : s.map Prod.fst = xs := List.map_fst_zip hc.1.ge
  have htf : t.map Prod.fst = xs := List.map_fst_zip hd.1.ge
  have hs : (s.map Prod.fst).Nodup := dense_nodup b hc.1
  have ht : (t.map Prod.fst).Nodup := dense_nodup b hd.1
  let rel : (Exponent n × R) → (Exponent n × R) → Prop :=
    fun a b => (toLex a.1 : Lex (Exponent n)) < toLex b.1
  let : Std.Irrefl rel := ⟨fun _ => lt_irrefl _⟩
  let : Std.Antisymm rel := ⟨fun _ _ h h' => (lt_asymm h h').elim⟩
  have hs' : (s.map (decodeRecord E.toScalarCoding)).Pairwise rel := by
    apply List.pairwise_map.mpr
    have h : (s.map Prod.fst).Pairwise
        (fun a b => (toLex a : Lex (Exponent n)) < toLex b) := by
      rw [hsf]
      exact boxExponents_pairwise_lex b
    have h' := (List.pairwise_map (f := Prod.fst)).mp h
    exact h'
  have ht' : (t.map (decodeRecord E.toScalarCoding)).Pairwise rel := by
    apply List.pairwise_map.mpr
    have h : (t.map Prod.fst).Pairwise
        (fun a b => (toLex a : Lex (Exponent n)) < toLex b) := by
      rw [htf]
      exact boxExponents_pairwise_lex b
    have h' := (List.pairwise_map (f := Prod.fst)).mp h
    exact h'
  have h := List.Subset.antisymm_of_pairwise hs' ht'
    (decoded_subset E hs ht he (hsf.trans htf.symm ▸ List.Subset.refl _))
    (decoded_subset E ht hs he.symm (htf.trans hsf.symm ▸ List.Subset.refl _))
  have hm := congrArg (List.map Prod.snd) h
  simp only [List.map_map] at hm
  change s.map (E.toScalarCoding.value ∘ Prod.snd) = t.map (E.toScalarCoding.value ∘ Prod.snd) at hm
  rw [← List.map_map, ← List.map_map] at hm
  have hcs : s.map Prod.snd = cs := List.map_snd_zip hc.1.le
  have hds : t.map Prod.snd = ds := List.map_snd_zip hd.1.le
  rwa [hcs, hds] at hm

theorem denseEquivalent_of_denote_eq (E : EffectiveRing R) {c d : DenseStorage n}
    (hc : c.Valid E.toScalarCoding) (hd : d.Valid E.toScalarCoding)
    (he : c.denote E.toScalarCoding = d.denote E.toScalarCoding) :
    c.Equivalent E.toScalarCoding d := by
  cases c with
  | none =>
    cases d with
    | none => rfl
    | some data =>
      obtain ⟨b, cs⟩ := data
      exact ((minimalBox E b cs hd).1 he.symm).elim
  | some data =>
    obtain ⟨b, cs⟩ := data
    cases d with
    | none => exact ((minimalBox E b cs hc).1 he).elim
    | some data =>
      obtain ⟨b', ds⟩ := data
      have hmin := minimalBox E b cs hc
      have hmin' := minimalBox E b' ds hd
      have hbb : b = b' := by
        funext i
        apply le_antisymm
        · exact hmin.2.2.2 b' (he ▸ hmin'.2.1) i
        · exact hmin'.2.2.2 b (he ▸ hmin.2.1) i
      subst b'
      exact congrArg (fun l => some (b, l)) (dense_same_box E b cs ds hc hd he)

theorem denseCanonical : Specs.GEO02.Storage.denseCanonical := by
  intro R inst n E p
  obtain ⟨s, hn, hs, h⟩ := coded_support E p
  obtain ⟨hd, he⟩ := sparseToDense_of_nodup E s hn hs
  exact ⟨_, hd, he.trans h, fun _ hd' he' => denseEquivalent_of_denote_eq E hd hd'
    ((he.trans h).trans he'.symm)⟩

theorem conversionsInverse : Specs.GEO02.Storage.conversionsInverse := by
  intro R inst n E order
  constructor
  · intro s hs
    obtain ⟨hd, he⟩ := sparseToDenseExact E order s hs
    obtain ⟨hs', he'⟩ := denseToSparseExact E order (sparseToDense E s) hd
    exact ⟨hd, sparseEquivalent_of_denote_eq E order hs' hs (he'.trans he)⟩
  · intro d hd
    obtain ⟨hs, he⟩ := denseToSparseExact E order d hd
    obtain ⟨hd', he'⟩ := sparseToDenseExact E order (denseToSparse E order d hd) hs
    exact denseEquivalent_of_denote_eq E hd' hd (he'.trans he)

end JointGeometry.GEO02.Storage
