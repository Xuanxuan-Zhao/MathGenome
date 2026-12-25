import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_ModuleDefs
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C01_01
import Mathlib.Data.List.MinMax
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C04_01_Divide

namespace JointGeometry.GEO02.ModuleDivision

open Specs.JointGeometry.GEO02.ModuleDefs
open Specs.JointGeometry.GEO02.ModuleDivision


variable {k : Type*} [Field k] {n r s : ℕ}

@[simp] private theorem coefficient_zero (t : Term n r) :
    coefficient (0 : FreeModule k n r) t = 0 := by
  simp [coefficient]

@[simp] private theorem coefficient_add (p q : FreeModule k n r) (t : Term n r) :
    coefficient (p + q) t = coefficient p t + coefficient q t :=
  rfl

@[simp] private theorem coefficient_sub (p q : FreeModule k n r) (t : Term n r) :
    coefficient (p - q) t = coefficient p t - coefficient q t :=
  rfl

private theorem support_add (p q : FreeModule k n r) {t : Term n r}
    (ht : t ∈ support (p + q)) : t ∈ support p ∨ t ∈ support q := by
  by_contra! h
  have hp := not_ne_iff.mp (mt (mem_support p t).mpr h.1)
  have hq := not_ne_iff.mp (mt (mem_support q t).mpr h.2)
  exact (mem_support _ _).mp ht (by simp [hp, hq])

private theorem support_sub (p q : FreeModule k n r) {t : Term n r}
    (ht : t ∈ support (p - q)) : t ∈ support p ∨ t ∈ support q := by
  by_contra! h
  have hp := not_ne_iff.mp (mt (mem_support p t).mpr h.1)
  have hq := not_ne_iff.mp (mt (mem_support q t).mpr h.2)
  exact (mem_support _ _).mp ht (by simp [hp, hq])

private theorem coefficient_single (u t : Term n r) (c : k) :
    coefficient (singleTerm u c) t = if t = u then c else 0 := by
  obtain ⟨a, i⟩ := u
  obtain ⟨b, j⟩ := t
  by_cases h : j = i
  · subst j
    simp [singleTerm, coefficient,
      MvPolynomial.coeff_monomial, eq_comm]
  · simp [singleTerm, coefficient, h]

private theorem support_single {u t : Term n r} {c : k}
    (h : t ∈ support (singleTerm u c)) : t = u := by
  by_contra hne
  exact (mem_support _ _).mp h (by simp [coefficient_single, hne])

private theorem shift_divisor {u t : Term n r} (hd : divides u t) :
    multiplyTerm (t.1 - u.1) u = t :=
  Prod.ext (tsub_add_cancel_of_le hd.2) hd.1

private theorem coefficient_shifted (a : Specs.JointGeometry.GEO02.ModuleDefs.Exponent n) (c : k) (p : FreeModule k n r)
    (u : Term n r) :
    coefficient (MvPolynomial.monomial a c • p) (multiplyTerm a u) =
      c * coefficient p u := by
  change (MvPolynomial.monomial a c * p u.2).coeff (a + u.1) = c * (p u.2).coeff u.1
  rw [MvPolynomial.coeff_monomial_mul]

private theorem support_shifted {a : Specs.JointGeometry.GEO02.ModuleDefs.Exponent n} {c : k} {p : FreeModule k n r}
    {t : Term n r} (ht : t ∈ support (MvPolynomial.monomial a c • p)) :
    ∃ u ∈ support p, multiplyTerm a u = t := by
  classical
  have hn := (mem_support _ _).mp ht
  change (MvPolynomial.monomial a c * p t.2).coeff t.1 ≠ 0 at hn
  rw [MvPolynomial.coeff_monomial_mul'] at hn
  split at hn
  · rename_i ha
    exact ⟨(t.1 - a, t.2), (mem_support _ _).mpr (right_ne_zero_of_mul hn),
      Prod.ext (by change a + (t.1 - a) = t.1; rw [add_comm, tsub_add_cancel_of_le ha]) rfl⟩
  · exact (hn rfl).elim

private theorem contribution_at_head
    (o : TermOrder n r) (G : Fin s → FreeModule k n r)
    (hG : ∀ i, G i ≠ 0) (hm : ∀ i, leadingCoefficient o (G i) (hG i) = 1)
    (t : Term n r) (c : k) (pick : Choice (heads o G hG) t) :
    coefficient (contribution G (record (heads o G hG) t c pick)) t = c := by
  cases pick with
  | inl i =>
    change coefficient (MvPolynomial.monomial (t.1 - (heads o G hG i).1) c • G i) t = c
    conv_lhs => arg 2; rw [← shift_divisor i.property]
    rw [coefficient_shifted]
    exact (congrArg (c * ·) (hm i)).trans (mul_one c)
  | inr _ => simp [record, contribution, coefficient_single]

private theorem contribution_le_head
    (o : TermOrder n r) (G : Fin s → FreeModule k n r) (hG : ∀ i, G i ≠ 0)
    (t : Term n r) (c : k) (pick : Choice (heads o G hG) t)
    (u : Term n r) (hu : u ∈ support (contribution G (record (heads o G hG) t c pick))) :
    o.order.le u t := by
  cases pick with
  | inl i =>
    change u ∈ support (MvPolynomial.monomial (t.1 - (heads o G hG i).1) c • G i) at hu
    obtain ⟨v, hv, rfl⟩ := support_shifted hu
    conv_rhs => rw [← shift_divisor i.property]
    rcases @lt_or_eq_of_le _ o.order.toPartialOrder _ _ ((ModuleDefs.leadingTerm_spec o (G i) (hG i)).2 v hv) with hlt | heq
    · exact @le_of_lt _ o.order.toPreorder _ _ (o.multiply_lt _ _ _ hlt)
    · exact @le_of_eq _ o.order.toPreorder _ _ (congrArg (multiplyTerm _) heq)
  | inr _ =>
    change u ∈ support (singleTerm t c) at hu
    exact @le_of_eq _ o.order.toPreorder _ _ (support_single hu)

theorem divisionStep : divisionStepType := by
  intro k _ n r s o G hG hm h hh pick
  dsimp only
  let t := leadingTerm o h hh
  let p := contribution G (record (heads o G hG) t (leadingCoefficient o h hh) pick)
  have hp : ∀ u ∈ support p, o.order.le u t := contribution_le_head o G hG t _ pick
  refine ⟨?_, hp⟩
  intro u hu
  change u ∈ support (h - p) at hu
  have hle : o.order.le u t := (support_sub h p hu).elim ((ModuleDefs.leadingTerm_spec o h hh).2 u) (hp u)
  refine @lt_of_le_of_ne _ o.order.toPartialOrder _ _ hle ?_
  rintro rfl
  have he : coefficient p t = coefficient h t := contribution_at_head o G hG hm t _ pick
  exact (mem_support _ _).mp hu (by change coefficient (h - p) t = 0; rw [coefficient_sub, he, sub_self])


private def searchDivisor (H : Fin s → Term n r) (t : Term n r) :
    (is : List (Fin s)) →
      {i : Fin s // divides (H i) t} ⊕ PLift (∀ i ∈ is, ¬ divides (H i) t)
  | [] => .inr ⟨by simp⟩
  | i :: is =>
    letI : Decidable (divides (H i) t) := by
      unfold divides
      infer_instance
    if hi : divides (H i) t then .inl ⟨i, hi⟩
    else
      match searchDivisor H t is with
      | .inl j => .inl j
      | .inr no => .inr ⟨by
          intro j hj
          rcases List.mem_cons.mp hj with rfl | hj
          · exact hi
          · exact no.down j hj⟩

/-- Use the first eligible generator in list order. -/
def firstDivisor (H : Fin s → Term n r) (t : Term n r) : Choice H t :=
  match searchDivisor H t (List.finRange s) with
  | .inl i => .inl i
  | .inr no => .inr ⟨fun i => no.down i (List.mem_finRange i)⟩

/-- Run division with an arbitrary admissible choice rule at every state. -/
noncomputable def divideWith (o : TermOrder n r) (G : Fin s → FreeModule k n r)
    (hG : ∀ i, G i ≠ 0) (hm : ∀ i, leadingCoefficient o (G i) (hG i) = 1)
    (pick : (h : FreeModule k n r) → (hh : h ≠ 0) →
      Choice (heads o G hG) (leadingTerm o h hh))
    (f : FreeModule k n r) : {es : List (Entry k n r s) // Runs o G hG f es} := by
  classical
  by_cases hf : f = 0
  · subst f
    exact ⟨[], .done⟩
  · refine o.wellFounded.fix (C := fun t => (h : FreeModule k n r) → (hh : h ≠ 0) →
      leadingTerm o h hh = t → {es : List (Entry k n r s) // Runs o G hG h es})
      ?_ (leadingTerm o f hf) f hf rfl
    intro t recur h hh ht
    let e := record (heads o G hG) (leadingTerm o h hh) (leadingCoefficient o h hh) (pick h hh)
    let next := h - contribution G e
    by_cases hz : next = 0
    · have last : Runs o G hG next [] := hz ▸ Runs.done
      exact ⟨[e], .step h hh (pick h hh) [] last⟩
    · have hlt : o.order.lt (leadingTerm o next hz) t := by
        rw [← ht]
        exact (divisionStep o G hG hm h hh (pick h hh)).1 _
          (ModuleDefs.leadingTerm_spec o next hz).1
      let tail := recur (leadingTerm o next hz) hlt next hz rfl
      exact ⟨e :: tail.val, .step h hh (pick h hh) tail.val tail.property⟩

theorem divisionTerminates : divisionTerminatesType := by
  intro k _ n r s o G hG hm f
  let result := divideWith o G hG hm (fun h hh => firstDivisor _ (leadingTerm o h hh)) f
  exact ⟨result.val, result.property⟩

private theorem sum_cons (G : Fin s → FreeModule k n r) (es : List (Entry k n r s))
    (e : Entry k n r s) :
    (∑ i, quotients (e :: es) i • G i) + remainder (e :: es) =
      ((∑ i, quotients es i • G i) + remainder es) + contribution G e := by
  classical
  cases e with
  | inl iq =>
    obtain ⟨i, q⟩ := iq
    simp only [quotients, add_smul, Finset.sum_add_distrib, remainder, contribution]
    have h (j : Fin s) :
        (if j = i then q else 0) • G j = if j = i then q • G j else 0 := by
      split <;> simp_all
    simp only [h, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ac_rfl
  | inr p =>
    simp only [quotients, remainder, contribution]
    ac_rfl

private theorem runs_zero (o : TermOrder n r) (G : Fin s → FreeModule k n r)
    (hG : ∀ i, G i ≠ 0) {es : List (Entry k n r s)} (run : Runs o G hG 0 es) :
    es = [] := by
  cases run with
  | done => rfl
  | step _ hn => exact (hn rfl).elim

theorem divisionCorrect : divisionCorrectType := by
  intro k _ n r s o G hG hm f es run
  induction run with
  | done =>
    refine ⟨by simp [quotients, remainder], ?_, by simp⟩
    intro t ht
    exact ((mem_support _ _).mp ht (coefficient_zero t)).elim
  | step h hh pick es run ih =>
    let t := leadingTerm o h hh
    let e := record (heads o G hG) t (leadingCoefficient o h hh) pick
    let next := h - contribution G e
    have ihEq : next = (∑ i, quotients es i • G i) + remainder es := ih.1
    refine ⟨?_, ?_, ?_⟩
    · change h = (∑ i, quotients (e :: es) i • G i) + remainder (e :: es)
      rw [sum_cons, ← ihEq]
      exact (sub_add_cancel h (contribution G e)).symm
    · cases pick with
      | inl i => exact ih.2.1
      | inr normal =>
        intro u hu
        change u ∈ support (singleTerm t (leadingCoefficient o h hh) + remainder es) at hu
        rcases support_add _ _ hu with hu | hu
        · have he := support_single hu
          exact he ▸ normal.down
        · exact ih.2.1 u hu
    · intro _ entry he u hu
      rcases List.mem_cons.mp he with rfl | he
      · exact (divisionStep o G hG hm h hh pick).2 u hu
      · by_cases hz : next = 0
        · have rz : Runs o G hG 0 es := hz ▸ run
          simp [runs_zero o G hG rz] at he
        · have hlt := (divisionStep o G hG hm h hh pick).1 _
            (ModuleDefs.leadingTerm_spec o next hz).1
          exact @le_trans _ o.order.toPreorder _ _ _ (ih.2.2 hz entry he u hu)
            (@le_of_lt _ o.order.toPreorder _ _ hlt)

private theorem support_quotient_product (G : Fin s → FreeModule k n r)
    (es : List (Entry k n r s)) (i : Fin s) (t : Term n r)
    (ht : t ∈ support (quotients es i • G i)) :
    ∃ e ∈ es, t ∈ support (contribution G e) := by
  induction es with
  | nil =>
    simp [quotients, zero_smul, coefficient_zero] at ht
  | cons e es ih =>
    cases e with
    | inr p => obtain ⟨e, he, ht⟩ := ih ht; exact ⟨e, List.mem_cons_of_mem _ he, ht⟩
    | inl iq =>
      obtain ⟨j, q⟩ := iq
      by_cases heq : i = j
      · subst j
        simp only [quotients, ite_true, add_smul] at ht
        rcases support_add _ _ ht with h | h
        · exact ⟨.inl (i, q), by simp, h⟩
        · obtain ⟨e, he, h⟩ := ih h
          exact ⟨e, List.mem_cons_of_mem _ he, h⟩
      · simp only [quotients, ite_eq_right heq, zero_add] at ht
        obtain ⟨e, he, h⟩ := ih ht
        exact ⟨e, List.mem_cons_of_mem _ he, h⟩

private theorem mem_quotient_record (es : List (Entry k n r s)) (i : Fin s)
    (a : Specs.JointGeometry.GEO02.ModuleDefs.Exponent n) (ha : a ∈ (quotients es i).support) :
    ∃ q : Polynomial k n, Sum.inl (i, q) ∈ es ∧ a ∈ q.support := by
  induction es with
  | nil => simp [quotients] at ha
  | cons e es ih =>
    cases e with
    | inr p => obtain ⟨q, hq, ha⟩ := ih ha; exact ⟨q, List.mem_cons_of_mem _ hq, ha⟩
    | inl iq =>
      obtain ⟨j, q⟩ := iq
      by_cases heq : i = j
      · subst j
        simp only [quotients, ite_true] at ha
        have hsplit : a ∈ q.support ∨ a ∈ (quotients es i).support := by
          by_contra! h
          have hq := MvPolynomial.notMem_support_iff.mp h.1
          have hes := MvPolynomial.notMem_support_iff.mp h.2
          exact (MvPolynomial.mem_support_iff.mp ha) (by
            rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hq, hes, add_zero])
        rcases hsplit with h | h
        · exact ⟨q, by simp, h⟩
        · obtain ⟨q', hq', h⟩ := ih h
          exact ⟨q', List.mem_cons_of_mem _ hq', h⟩
      · simp only [quotients, ite_eq_right heq, zero_add] at ha
        obtain ⟨q', hq', h⟩ := ih ha
        exact ⟨q', List.mem_cons_of_mem _ hq', h⟩

private theorem recorded_monomial (o : TermOrder n r) (G : Fin s → FreeModule k n r)
    (hG : ∀ i, G i ≠ 0) {f : FreeModule k n r} {es : List (Entry k n r s)}
    (run : Runs o G hG f es) (i : Fin s) (q : Polynomial k n) (hq : Sum.inl (i, q) ∈ es) :
    ∃ a c, q = MvPolynomial.monomial a c := by
  induction run with
  | done => simp at hq
  | step h hh pick es run ih =>
    rcases List.mem_cons.mp hq with hq | hq
    · cases pick with
      | inl j =>
        have he := congrArg Prod.snd (Sum.inl.inj hq)
        exact ⟨_, _, he⟩
      | inr no => exact (Sum.inl_ne_inr hq).elim
    · exact ih hq

theorem divisionQuotientBound : divisionQuotientBoundType := by
  intro k _ n r s o G hG hm f es run hf i
  have bound := (divisionCorrect o G hG hm f es run).2.2 hf
  constructor
  · intro t ht
    obtain ⟨e, he, ht⟩ := support_quotient_product G es i t ht
    exact bound _ he _ ht
  · intro a ha
    obtain ⟨q, hq, ha⟩ := mem_quotient_record es i a ha
    obtain ⟨b, c, rfl⟩ := recorded_monomial o G hG run i q hq
    have hcoeff := MvPolynomial.mem_support_iff.mp ha
    rw [MvPolynomial.coeff_monomial] at hcoeff
    split at hcoeff
    · rename_i he
      subst b
      apply bound _ hq
      apply (mem_support _ _).mpr
      change coefficient (MvPolynomial.monomial a c • G i)
        (multiplyTerm a (heads o G hG i)) ≠ 0
      rw [coefficient_shifted, show coefficient (G i) (heads o G hG i) = 1 from hm i, mul_one]
      exact hcoeff
    · exact (hcoeff rfl).elim

private theorem termDegree_shift (shifts : Fin r → ℤ) (a : Specs.JointGeometry.GEO02.ModuleDefs.Exponent n) (t : Term n r) :
    termDegree shifts (multiplyTerm a t) = (∑ i, a i : ℕ) + termDegree shifts t := by
  simp [termDegree, multiplyTerm, Finsupp.add_apply,
    Finset.sum_add_distrib, Nat.cast_add, add_assoc]

private theorem contribution_homogeneous
    (o : TermOrder n r) (G : Fin s → FreeModule k n r) (hG : ∀ i, G i ≠ 0)
    (shifts : Fin r → ℤ) (d : ℤ) (degrees : Fin s → ℤ)
    (hgen : ∀ i, isHomogeneous shifts (degrees i) (G i))
    (t : Term n r) (ht : termDegree shifts t = d) (c : k)
    (pick : Choice (heads o G hG) t) :
    isHomogeneous shifts d (contribution G (record (heads o G hG) t c pick)) := by
  intro u hu
  cases pick with
  | inl i =>
    let a := t.1 - (heads o G hG i).1
    change u ∈ support (MvPolynomial.monomial a c • G i) at hu
    obtain ⟨v, hv, rfl⟩ := support_shifted hu
    have headDegree : termDegree shifts (heads o G hG i) = degrees i :=
      hgen i _ (ModuleDefs.leadingTerm_spec o (G i) (hG i)).1
    calc
      termDegree shifts (multiplyTerm a v) = (∑ j, a j : ℕ) + degrees i := by
        rw [termDegree_shift, hgen i v hv]
      _ = termDegree shifts (multiplyTerm a (heads o G hG i)) := by
        rw [termDegree_shift, headDegree]
      _ = d := (congrArg (termDegree shifts) (shift_divisor i.property)).trans ht
  | inr _ =>
    change u ∈ support (singleTerm t c) at hu
    rwa [support_single hu]

theorem divisionHomogeneous : divisionHomogeneousType := by
  intro k _ n r s o G hG hm shifts d degrees f es hgen hf run
  induction run with
  | done =>
    refine ⟨by simp, ?_⟩
    intro t ht
    exact ((mem_support _ _).mp ht (coefficient_zero t)).elim
  | step h hh pick es run ih =>
    let t := leadingTerm o h hh
    let e := record (heads o G hG) t (leadingCoefficient o h hh) pick
    have he : isHomogeneous shifts d (contribution G e) :=
      contribution_homogeneous o G hG shifts d degrees hgen t
        (hf t (ModuleDefs.leadingTerm_spec o h hh).1) _ pick
    have nextHom : isHomogeneous shifts d (h - contribution G e) :=
      fun u hu => (support_sub h (contribution G e) hu).elim (hf u) (he u)
    have tail := ih nextHom
    refine ⟨?_, ?_⟩
    · intro entry hm
      rcases List.mem_cons.mp hm with rfl | hm
      · exact he
      · exact tail.1 entry hm
    · cases pick with
      | inl i => exact tail.2
      | inr normal =>
        intro u hu
        change u ∈ support (singleTerm t (leadingCoefficient o h hh) + remainder es) at hu
        exact (support_add _ _ hu).elim (he u) (tail.2 u)



section CodedDivision

open _root_.JointGeometry (EffectiveRing SparseStorage StorageOrder)
open private sparse_nodup coeff_mem support_record exponent_apply
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C01_01_Storage

local notation "RawExponent" => _root_.JointGeometry.Exponent

variable {E : EffectiveRing k} {storage : StorageOrder n}

private abbrev RawTerm (n r : ℕ) := Fin r × RawExponent n × ℕ

private def finiteExponent (a : RawExponent n) : Specs.JointGeometry.GEO02.ModuleDefs.Exponent n where
  support := Finset.univ.filter fun i => a i ≠ 0
  toFun := a
  mem_support_toFun := by simp

private theorem finiteExponent_eq (a : RawExponent n) :
    finiteExponent a = _root_.JointGeometry.Exponent.toFinsupp a :=
  Finsupp.ext fun i => (exponent_apply a i).symm

private def rawTerm (e : RawTerm n r) : Term n r :=
  (finiteExponent e.2.1, e.1)

private def codedTerms (v : CodedVector E storage r) : List (RawTerm n r) :=
  (List.finRange r).flatMap fun i => (v i).val.map fun e => (i, e)

private theorem mem_codedTerms (v : CodedVector E storage r) (e : RawTerm n r) :
    e ∈ codedTerms v ↔ e.2 ∈ (v e.1).val := by
  constructor
  · intro h
    obtain ⟨i, _, h⟩ := List.mem_flatMap.mp h
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
    exact ha
  · intro h
    exact List.mem_flatMap.mpr ⟨e.1, List.mem_finRange _, List.mem_map.mpr ⟨e.2, h, rfl⟩⟩

private theorem coeff_codedTerms {v : CodedVector E storage r} {e : RawTerm n r}
    (he : e ∈ codedTerms v) :
    coefficient v.denote (rawTerm e) = E.toScalarCoding.value e.2.2 := by
  change ((v e.1).val.denote E.toScalarCoding).coeff (finiteExponent e.2.1) = _
  rw [finiteExponent_eq, coeff_mem E (sparse_nodup (v e.1).property) ((mem_codedTerms v e).mp he)]

private theorem support_codedTerms (v : CodedVector E storage r) (t : Term n r) :
    t ∈ support v.denote ↔ ∃ e ∈ codedTerms v, rawTerm e = t := by
  constructor
  · intro ht
    have h := (mem_support _ _).mp ht
    change (v.denote t.2).coeff t.1 ≠ 0 at h
    obtain ⟨e, he, heq, _⟩ := support_record E (sparse_nodup (v t.2).property)
      (MvPolynomial.mem_support_iff.mpr h)
    refine ⟨(t.2, e), (mem_codedTerms v _).mpr he, Prod.ext ?_ rfl⟩
    exact (finiteExponent_eq e.1).trans heq
  · rintro ⟨e, he, rfl⟩
    apply (mem_support _ _).mpr
    rw [coeff_codedTerms he]
    exact ((v e.1).property.2 _ ((mem_codedTerms v e).mp he)).2

private def inspectHead (o : TermOrder n r) (v : CodedVector E storage r) : Option (RawTerm n r) :=
  @List.argmax _ _ o.order.toPreorder o.order.toDecidableLT rawTerm (codedTerms v)

private theorem inspect_none (o : TermOrder n r) (v : CodedVector E storage r)
    (he : inspectHead o v = none) : v.denote = 0 := by
  have hempty := @List.argmax_eq_none _ _ o.order.toPreorder o.order.toDecidableLT
    (f := rawTerm) (l := codedTerms v) |>.mp he
  by_contra hn
  obtain ⟨e, he, _⟩ := (support_codedTerms v _).mp (ModuleDefs.leadingTerm_spec o v.denote hn).1
  simp [hempty] at he

private theorem inspect_mem (o : TermOrder n r) (v : CodedVector E storage r) {e : RawTerm n r}
    (he : inspectHead o v = some e) : e ∈ codedTerms v :=
  @List.argmax_mem _ _ o.order.toPreorder o.order.toDecidableLT _ _ _
    (Option.mem_def.mpr he)

private theorem inspect_some (o : TermOrder n r) (v : CodedVector E storage r) {e : RawTerm n r}
    (he : inspectHead o v = some e) :
    ∃ hn : v.denote ≠ 0, rawTerm e = leadingTerm o v.denote hn := by
  have hm := inspect_mem o v he
  have hm' := (support_codedTerms v (rawTerm e)).mpr ⟨e, hm, rfl⟩
  have hn : v.denote ≠ 0 := fun h => (mem_support _ _).mp hm' (h ▸ coefficient_zero _)
  obtain ⟨v', hv', hv'e⟩ :=
    (support_codedTerms v _).mp (ModuleDefs.leadingTerm_spec o v.denote hn).1
  refine ⟨hn, @le_antisymm _ o.order.toPartialOrder _ _
    ((ModuleDefs.leadingTerm_spec o v.denote hn).2 _ hm') ?_⟩
  have hhead : rawTerm v' = leadingTerm o v.denote hn := hv'e
  rw [← hhead]
  exact @List.le_of_mem_argmax _ _ o.order _ _ _ _ hv' (Option.mem_def.mpr he)

private def headCode (o : TermOrder n r) (v : CodedVector E storage r) (hv : v.denote ≠ 0) :
    RawTerm n r :=
  match h : inspectHead o v with
  | some e => e
  | none => (hv (inspect_none o v h)).elim

private theorem headCode_spec (o : TermOrder n r) (v : CodedVector E storage r) (hv : v.denote ≠ 0) :
    rawTerm (headCode o v hv) = leadingTerm o v.denote hv := by
  unfold headCode
  split
  · rename_i e he
    obtain ⟨_, h⟩ := inspect_some o v he
    exact h
  · rename_i he
    exact (hv (inspect_none o v he)).elim

private def codedRecord (H : Fin s → Term n r) (e : RawTerm n r)
    (pick : Choice H (rawTerm e)) : CodedEntry n r s :=
  match pick with
  | .inl i => .inl (i, fun j => e.2.1 j - (H i).1 j, e.2.2)
  | .inr _ => .inr e

private theorem codedRecord_denote (H : Fin s → Term n r) (e : RawTerm n r)
    (pick : Choice H (rawTerm e)) :
    (codedRecord H e pick).denote E.toScalarCoding =
      record H (rawTerm e) (E.toScalarCoding.value e.2.2) pick := by
  cases pick with
  | inl i =>
    have h : _root_.JointGeometry.Exponent.toFinsupp (fun j => e.2.1 j - (H i).1 j) =
        (rawTerm e).1 - (H i).1 := by
      ext j
      rw [exponent_apply, Finsupp.tsub_apply]
      rfl
    simp [codedRecord, CodedEntry.denote, record, h]
  | inr no =>
    simp [codedRecord, CodedEntry.denote, record, rawTerm, finiteExponent_eq]

private def emptyCode (E : EffectiveRing k) (storage : StorageOrder n) :
    {p : SparseStorage n // p.Valid E.toScalarCoding storage} :=
  ⟨[], by simp [SparseStorage.Valid]⟩

private def monomialCode (E : EffectiveRing k) (storage : StorageOrder n)
    (a : RawExponent n) (c : ℕ) (hc : E.toScalarCoding.Valid c ∧ E.toScalarCoding.value c ≠ 0) :
    {p : SparseStorage n // p.Valid E.toScalarCoding storage} :=
  ⟨[(a, c)], by simpa [SparseStorage.Valid] using hc⟩

private theorem denote_monomialCode (E : EffectiveRing k) (storage : StorageOrder n)
    (a : RawExponent n) (c : ℕ) (hc : E.toScalarCoding.Valid c ∧ E.toScalarCoding.value c ≠ 0) :
    (monomialCode E storage a c hc).val.denote E.toScalarCoding =
      MvPolynomial.monomial (_root_.JointGeometry.Exponent.toFinsupp a) (E.toScalarCoding.value c) := by
  simp [monomialCode, SparseStorage.denote]

private def codedContribution (G : Fin s → CodedVector E storage r) (e : CodedEntry n r s)
    (hc : match e with
      | .inl (_, _, c) | .inr (_, _, c) => E.toScalarCoding.Valid c ∧ E.toScalarCoding.value c ≠ 0) :
    CodedVector E storage r :=
  match e with
  | .inl (i, a, c) => fun j =>
    let q := monomialCode E storage a c hc
    let p := G i j
    ⟨Arithmetic.convolutionMul E storage q.val p.val q.property p.property,
      (Arithmetic.convolutionMulExact E storage q.val p.val q.property p.property).1⟩
  | .inr (i, a, c) => fun j => if j = i then monomialCode E storage a c hc else emptyCode E storage

private theorem codedContribution_denote (G : Fin s → CodedVector E storage r) (e : CodedEntry n r s)
    (hc : match e with
      | .inl (_, _, c) | .inr (_, _, c) => E.toScalarCoding.Valid c ∧ E.toScalarCoding.value c ≠ 0) :
    (codedContribution G e hc).denote =
      contribution (fun i => (G i).denote) (e.denote E.toScalarCoding) := by
  funext j
  rcases e with ⟨i, a, c⟩ | ⟨i, a, c⟩
  · let q := monomialCode E storage a c hc
    let p := G i j
    change (Arithmetic.convolutionMul E storage q.val p.val q.property p.property).denote
      E.toScalarCoding = _ * (G i).denote j
    rw [(Arithmetic.convolutionMulExact E storage q.val p.val q.property p.property).2]
    rw [denote_monomialCode]
    rfl
  · by_cases h : j = i
    · simp [codedContribution, CodedVector.denote, CodedEntry.denote, contribution,
        singleTerm, h, denote_monomialCode]
    · simp [codedContribution, CodedVector.denote, CodedEntry.denote, contribution,
        singleTerm, h, emptyCode, SparseStorage.denote]

private def codedDifference (v w : CodedVector E storage r) : CodedVector E storage r := fun j =>
  let p := v j
  let q := w j
  let neg := Arithmetic.negate E storage q.val q.property
  have hn := (Arithmetic.negateExact E storage q.val q.property).1
  ⟨Arithmetic.mergeAdd E storage p.val neg p.property hn,
    (Arithmetic.mergeAddExact E storage p.val neg p.property hn).1⟩

private theorem codedDifference_denote (v w : CodedVector E storage r) :
    (codedDifference v w).denote = v.denote - w.denote := by
  funext j
  rw [Pi.sub_apply, sub_eq_add_neg]
  unfold codedDifference CodedVector.denote
  rw [(Arithmetic.mergeAddExact _ _ _ _ _ _).2, (Arithmetic.negateExact _ _ _ _).2]


private theorem record_congr {H H' : Fin s → Term n r} {t t' : Term n r} {c c' : k}
    (hH : H = H') (ht : t = t') (hc : c = c') (pick : Choice H t) :
    ∃ pick' : Choice H' t', record H t c pick = record H' t' c' pick' := by
  subst H' t' c'
  exact ⟨pick, rfl⟩

private structure CodedStep (o : TermOrder n r) (G : Fin s → CodedVector E storage r)
    (hG : ∀ i, (G i).denote ≠ 0) (v : CodedVector E storage r) (hv : v.denote ≠ 0) where
  entry : CodedEntry n r s
  valid : entry.Valid E.toScalarCoding
  next : CodedVector E storage r
  sound :
    ∃ pick : Choice (heads o (fun i => (G i).denote) hG) (leadingTerm o v.denote hv),
      entry.denote E.toScalarCoding =
        record _ (leadingTerm o v.denote hv) (leadingCoefficient o v.denote hv) pick ∧
      next.denote =
        v.denote - contribution (fun i => (G i).denote) (entry.denote E.toScalarCoding)

private def codedStep (o : TermOrder n r) (G : Fin s → CodedVector E storage r)
    (hG : ∀ i, (G i).denote ≠ 0)
    (H : Fin s → Term n r) (hH : H = heads o (fun i => (G i).denote) hG)
    (v : CodedVector E storage r) (hv : v.denote ≠ 0) (e : RawTerm n r)
    (he : inspectHead o v = some e) : CodedStep o G hG v hv := by
  let pick := firstDivisor H (rawTerm e)
  let entry := codedRecord H e pick
  have mem := inspect_mem o v he
  have code := (v e.1).property.2 e.2 ((mem_codedTerms v e).mp mem)
  have hcoef : match entry with
    | .inl (_, _, c) | .inr (_, _, c) => E.toScalarCoding.Valid c ∧ E.toScalarCoding.value c ≠ 0 := by
    dsimp only [entry, codedRecord]
    cases pick <;> exact code
  have valid : entry.Valid E.toScalarCoding := by
    dsimp only [entry, codedRecord]
    cases pick <;> exact code.1
  refine ⟨entry, valid, codedDifference v (codedContribution G entry hcoef), ?_⟩
  obtain ⟨_, headEq⟩ := inspect_some o v he
  have coeffEq : E.toScalarCoding.value e.2.2 = leadingCoefficient o v.denote hv := by
    have hc := (coeff_codedTerms mem).symm
    rw [headEq] at hc
    exact hc
  obtain ⟨pick', eq⟩ := record_congr hH headEq coeffEq pick
  refine ⟨pick', (codedRecord_denote H e pick).trans eq, ?_⟩
  rw [codedDifference_denote, codedContribution_denote]

private abbrev CodedTrace (o : TermOrder n r) (G : Fin s → CodedVector E storage r)
    (hG : ∀ i, (G i).denote ≠ 0) (v : CodedVector E storage r) :=
  {es : List (CodedEntry n r s) // (∀ e ∈ es, e.Valid E.toScalarCoding) ∧
    Runs o (fun i => (G i).denote) hG v.denote (es.map (CodedEntry.denote E.toScalarCoding))}

private def CodedStep.prepend {o : TermOrder n r} {G : Fin s → CodedVector E storage r}
    {hG : ∀ i, (G i).denote ≠ 0} {v : CodedVector E storage r} {hv : v.denote ≠ 0}
    (step : CodedStep o G hG v hv) (tail : CodedTrace o G hG step.next) : CodedTrace o G hG v := by
  refine ⟨step.entry :: tail.val, ?_, ?_⟩
  · intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact step.valid
    · exact tail.property.1 e he
  · obtain ⟨pick, hrec, hnext⟩ := step.sound
    rw [List.map_cons, hrec]
    apply Runs.step _ _ pick
    rw [← hrec, ← hnext]
    exact tail.property.2

private theorem CodedStep.descent {o : TermOrder n r} {G : Fin s → CodedVector E storage r}
    {hG : ∀ i, (G i).denote ≠ 0} {v : CodedVector E storage r} {hv : v.denote ≠ 0}
    (step : CodedStep o G hG v hv)
    (hm : ∀ i, leadingCoefficient o (G i).denote (hG i) = 1)
    (hn : step.next.denote ≠ 0) :
    o.order.lt (leadingTerm o step.next.denote hn) (leadingTerm o v.denote hv) := by
  obtain ⟨pick, hrec, hnext⟩ := step.sound
  apply (divisionStep o _ hG hm v.denote hv pick).1
  rw [← hrec, ← hnext]
  exact (ModuleDefs.leadingTerm_spec o step.next.denote hn).1

private def emptyTrace (o : TermOrder n r) (G : Fin s → CodedVector E storage r)
    (hG : ∀ i, (G i).denote ≠ 0) (v : CodedVector E storage r) (hv : v.denote = 0) :
    CodedTrace o G hG v :=
  ⟨[], by simp, by rw [hv]; exact Runs.done⟩

/-- Execute division on sparse codes using the first divisible generator.
Each recursive call is justified by decrease of the inspected module term. -/
def divideCoded (o : TermOrder n r) (G : Fin s → CodedVector E storage r)
    (hG : ∀ i, (G i).denote ≠ 0) (hm : ∀ i, leadingCoefficient o (G i).denote (hG i) = 1)
    (f : CodedVector E storage r) : CodedTrace o G hG f := by
  let H : Fin s → Term n r := fun i => rawTerm (headCode o (G i) (hG i))
  have hH : H = heads o (fun i => (G i).denote) hG :=
    funext fun i => headCode_spec o (G i) (hG i)
  exact match he : inspectHead o f with
  | none => emptyTrace o G hG f (inspect_none o f he)
  | some e => o.wellFounded.fix
      (C := fun t => (v : CodedVector E storage r) → (a : RawTerm n r) →
        inspectHead o v = some a → rawTerm a = t → CodedTrace o G hG v)
      (fun t recur v a ha ht => by
        have hv : v.denote ≠ 0 := by obtain ⟨hv, _⟩ := inspect_some o v ha; exact hv
        let step := codedStep o G hG H hH v hv a ha
        exact match hb : inspectHead o step.next with
        | none => step.prepend (emptyTrace o G hG step.next (inspect_none o step.next hb))
        | some b => step.prepend (recur (rawTerm b) (by
            obtain ⟨hn, hnext⟩ := inspect_some o step.next hb
            obtain ⟨_, hhead⟩ := inspect_some o v ha
            rw [hnext, ← ht, hhead]
            exact step.descent hm hn) step.next b hb rfl))
      (rawTerm e) f e he rfl

theorem codedDivisionTerminates : codedDivisionTerminatesType := by
  intro k _ n r s E storage o G hG hm f
  let result := divideCoded o G hG hm f
  exact ⟨result.val, result.property⟩

end CodedDivision

end JointGeometry.GEO02.ModuleDivision
