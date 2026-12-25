import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_IncrementalLinear
import Mathlib.Tactic.Ring

namespace JointGeometry.GEO02.IncrementalLinear

open scoped BigOperators

variable {K : Type*} [Field K] {E : JointGeometry.EffectiveField K}
variable {D r : ℕ}

@[simp] private theorem value_zero : value (zero E) = 0 := by
  simp [zero, value, JointGeometry.ScalarCoding.value, E.zero_correct]

@[simp] private theorem value_add (a b : Code E) : value (add a b).1 = value a + value b := by
  change (E.toScalarCoding.decode (E.add.run (a.1, b.1) ⟨a.2, b.2⟩).1).getD 0 = _
  rw [(E.add.run (a.1, b.1) ⟨a.2, b.2⟩).2, Option.getD_some]
  rfl

@[simp] private theorem value_neg (a : Code E) : value (neg a).1 = -value a := by
  change (E.toScalarCoding.decode (E.neg.run a.1 a.2).1).getD 0 = _
  rw [(E.neg.run a.1 a.2).2, Option.getD_some]
  rfl

@[simp] private theorem value_mul (a b : Code E) : value (mul a b).1 = value a * value b := by
  change (E.toScalarCoding.decode (E.mul.run (a.1, b.1) ⟨a.2, b.2⟩).1).getD 0 = _
  rw [(E.mul.run (a.1, b.1) ⟨a.2, b.2⟩).2, Option.getD_some]
  rfl

@[simp] private theorem value_inv (a : Code E) (h : value a ≠ 0) :
    value (inv a h).1 = (value a)⁻¹ := by
  change (E.toScalarCoding.decode (E.inv.run a.1 ⟨a.2, h⟩).1).getD 0 = _
  rw [(E.inv.run a.1 ⟨a.2, h⟩).2, Option.getD_some]
  rfl

@[simp] private theorem bind_value (a : Meter α) (f : α → Meter β) :
    (a.bind f).1 = (f a.1).1 := rfl

@[simp] private theorem bind_cost (a : Meter α) (f : α → Meter β) :
    (a.bind f).2 = a.2 + (f a.1).2 := rfl

@[simp] private theorem tabulate_get (f : Fin n → Meter α) (i : Fin n) :
    (tabulate f).1[i] = (f i).1 := by simp [tabulate]

private theorem tabulate_cost (f : Fin n → Meter α) (c : ℕ) (h : ∀ i, (f i).2 = c) :
    (tabulate f).2 = n * c := by
  simp [tabulate, Vector.toList_ofFn, List.map_ofFn, Function.comp_def, h, List.ofFn_const]

@[simp] private theorem vectorValue_ofFn (f : Fin n → Code E) (i : Fin n) :
    vectorValue (Vector.ofFn f) i = value (f i) := by
  simp [vectorValue]

private theorem combination_apply (columns : Fin r → Fin D → K) (c : Fin r → K) (i : Fin D) :
    combination columns c i = ∑ j, c j * columns j i := by
  simp [combination, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

private theorem combination_mem {columns : Fin r → Fin D → K}
    (S : Submodule K (Fin D → K)) (h : ∀ i, columns i ∈ S) (c : Fin r → K) :
    combination columns c ∈ S :=
  Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (h i)

private theorem eliminate_column (a : Accumulator E D r) (row : Row E D r) (i : Fin D) :
    vectorValue (eliminate a row).1.1 i =
      vectorValue a.1 i - vectorValue a.1 row.pivot * vectorValue row.column i := by
  simp [eliminate, vectorValue, tabulate, sub_eq_add_neg]

private theorem eliminate_transform (a : Accumulator E D r) (row : Row E D r) (j : Fin r) :
    vectorValue (eliminate a row).1.2 j =
      vectorValue a.2 j + vectorValue a.1 row.pivot * vectorValue row.transform j := by
  simp [eliminate, vectorValue, tabulate]

private theorem reduce_equation (columns : Fin r → Fin D → K) (rows : List (Row E D r))
    (h : ∀ row ∈ rows, vectorValue row.column = combination columns (vectorValue row.transform))
    (a : Accumulator E D r) :
    vectorValue (reduce rows a).1.1 + combination columns (vectorValue (reduce rows a).1.2) =
      vectorValue a.1 + combination columns (vectorValue a.2) := by
  induction rows generalizing a with
  | nil => rfl
  | cons row rows ih =>
    simp only [reduce, bind_value]
    rw [ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]
    ext i
    simp only [Pi.add_apply, eliminate_column, combination_apply, eliminate_transform]
    have hc := congrFun (h row (by simp)) i
    rw [combination_apply] at hc
    rw [hc]
    simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring

private theorem reduce_preserves_zero (rows : List (Row E D r)) (i : Fin D)
    (h : ∀ row ∈ rows, vectorValue row.column i = 0) (a : Accumulator E D r)
    (ha : vectorValue a.1 i = 0) : vectorValue (reduce rows a).1.1 i = 0 := by
  induction rows generalizing a with
  | nil => exact ha
  | cons row rows ih =>
    simp only [reduce, bind_value]
    apply ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    simp [eliminate_column, ha, h row (by simp)]

private theorem reduce_pivot_zero (rows : List (Row E D r))
    (hn : ∀ row ∈ rows, vectorValue row.column row.pivot = 1)
    (ht : rows.Pairwise (fun a b => vectorValue b.column a.pivot = 0))
    (a : Accumulator E D r) (row : Row E D r) (hr : row ∈ rows) :
    vectorValue (reduce rows a).1.1 row.pivot = 0 := by
  induction rows generalizing a with
  | nil => simp at hr
  | cons head tail ih =>
    simp only [reduce, bind_value]
    rw [List.pairwise_cons] at ht
    rcases List.mem_cons.mp hr with rfl | hr
    · apply reduce_preserves_zero _ _ ht.1
      simp [eliminate_column, hn row (by simp)]
    · exact ih (fun b hb => hn b (List.mem_cons_of_mem _ hb)) ht.2 _ hr

/-- A vector in the span of echelon columns with zero at every pivot is zero. -/
private theorem span_separated (rows : List (Row E D r))
    (hn : ∀ row ∈ rows, vectorValue row.column row.pivot = 1)
    (ht : rows.Pairwise (fun a b => vectorValue b.column a.pivot = 0))
    (v : Fin D → K) (hv : v ∈ Submodule.span K (rowSet rows))
    (hz : ∀ row ∈ rows, v row.pivot = 0) : v = 0 := by
  induction rows generalizing v with
  | nil =>
    have he : rowSet ([] : List (Row E D r)) = ∅ := by ext w; simp [rowSet]
    simpa [he] using hv
  | cons row rows ih =>
    have he : rowSet (row :: rows) = insert (vectorValue row.column) (rowSet rows) := by
      ext w
      simp [rowSet, List.mem_cons, or_and_right, exists_or, eq_comm]
    rw [he, Submodule.mem_span_insert] at hv
    obtain ⟨t, u, hu, huv⟩ := hv
    rw [List.pairwise_cons] at ht
    have vanishes (z : Fin D → K) (hz : z ∈ Submodule.span K (rowSet rows)) :
        z row.pivot = 0 := by
      induction hz using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨b, hb, rfl⟩ := hw
        exact ht.1 b hb
      | zero => rfl
      | add x y _ _ hx hy => simp [hx, hy]
      | smul a x _ hx => simp [hx]
    have hu0 := vanishes u hu
    have hc := hz row (by simp)
    rw [huv] at hc
    have hz_t : t = 0 := by simpa [hu0, hn row (by simp)] using hc
    have hvu : v = u := by simpa [hz_t] using huv
    exact hvu.trans (ih (fun b hb => hn b (List.mem_cons_of_mem _ hb)) ht.2 u hu
      (fun b hb => hvu ▸ hz b (List.mem_cons_of_mem _ hb)))

private theorem findPivot_none (v : Vector (Code E) D) (is : List (Fin D))
    (h : (findPivot v is).1 = none) : ∀ i ∈ is, vectorValue v i = 0 := by
  induction is with
  | nil => simp
  | cons j js ih =>
    simp only [findPivot, bind_value] at h
    split at h
    next hj =>
      intro i hi
      rcases List.mem_cons.mp hi with rfl | hi
      · exact (testZero v[i]).1.2.mp hj
      · exact ih h i hi
    next => simp at h

private theorem pivots_nodup (rows : List (Row E D r))
    (hn : ∀ row ∈ rows, vectorValue row.column row.pivot = 1)
    (ht : rows.Pairwise (fun a b => vectorValue b.column a.pivot = 0)) :
    (rows.map Row.pivot).Nodup := by
  induction rows with
  | nil => simp
  | cons row rows ih =>
    rw [List.pairwise_cons] at ht
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih (fun b hb => hn b (List.mem_cons_of_mem _ hb)) ht.2⟩
    intro hm
    obtain ⟨b, hb, he⟩ := List.mem_map.mp hm
    have hz := ht.1 b hb
    rw [← he, hn b (List.mem_cons_of_mem _ hb)] at hz
    exact one_ne_zero hz

theorem rank_le : rankSpec := by
  intro K _ E D r s h
  obtain ⟨hl, _, hn, ht, _⟩ := h
  simpa [hl] using (pivots_nodup s.rows (fun b hb => (hn b hb).1) ht).length_le_card

theorem empty_valid : emptySpec := by
  intro K _ E D
  refine ⟨rfl, linearIndependent_empty_type, ?_, List.Pairwise.nil, ?_⟩
  · simp [empty]
  · intro i
    exact Fin.elim0 i

private theorem findPivot_cost (v : Vector (Code E) D) (is : List (Fin D)) :
    (findPivot v is).2 ≤ is.length := by
  induction is with
  | nil => simp [findPivot]
  | cons i is ih =>
    simp only [findPivot, bind_cost, List.length_cons]
    change 1 + (if h : (testZero v[i]).1.1 = true then findPivot v is
      else (some ⟨i, fun hz => h ((testZero v[i]).1.2.mpr hz)⟩, 0)).2 ≤ _
    split
    · omega
    · simp

private theorem eliminate_cost (a : Accumulator E D r) (row : Row E D r) :
    (eliminate a row).2 = 1 + 2 * D + 2 * r := by
  simp only [eliminate, bind_cost]
  rw [tabulate_cost _ 2 (fun _ => rfl), tabulate_cost _ 2 (fun _ => rfl)]
  change 1 + (D * 2 + (r * 2 + 0)) = _
  omega

private theorem reduce_cost (rows : List (Row E D r)) (a : Accumulator E D r) :
    (reduce rows a).2 = rows.length * (1 + 2 * D + 2 * r) := by
  induction rows generalizing a with
  | nil => simp [reduce]
  | cons row rows ih =>
    simp [reduce, eliminate_cost, ih, Nat.add_mul, Nat.add_comm]

private theorem extend_cost (s : State E D r) (w : Vector (Code E) D)
    (a : Accumulator E D r) (p : {i : Fin D // vectorValue a.1 i ≠ 0}) :
    (extend s w a p).2 = 1 + D + 2 * r := by
  simp only [extend, bind_cost]
  rw [tabulate_cost _ 1 (fun _ => rfl), tabulate_cost _ 2 (fun _ => rfl)]
  change 1 + (D * 1 + (r * 2 + 0)) = _
  omega

theorem update_cost : costSpec := by
  refine ⟨10, ?_⟩
  intro K _ E D r s w hs hD
  have hr := rank_le s hs
  have hn : s.rows.length = r := hs.1
  have hbound : (update s w).2 ≤ r * (1 + 2 * D + 2 * r) + D + (1 + D + 2 * r) := by
    unfold update
    simp only [bind_cost, reduce_cost, hn]
    generalize (reduce s.rows (w, Vector.ofFn fun _ => zero E)).1 = reduced
    have hp := findPivot_cost reduced.1 (List.finRange D)
    rw [List.length_finRange] at hp
    cases (findPivot reduced.1 (List.finRange D)).1 with
    | none => simp; omega
    | some p => simp only [bind_cost, extend_cost, Nat.add_zero]; omega
  calc
    _ ≤ r * (1 + 2 * D + 2 * r) + D + (1 + D + 2 * r) := hbound
    _ ≤ D * (5 * D) + 5 * D := by
      have h₁ : r * (1 + 2 * D + 2 * r) ≤ D * (5 * D) :=
        Nat.mul_le_mul hr (by omega)
      omega
    _ ≤ 10 * D ^ 2 := by
      have h₁ : D ≤ D * D := by simpa using Nat.mul_le_mul_left D hD
      nlinarith

theorem update_zero_dimension : zeroDimensionSpec := by
  intro K _ E r s w hs
  have he : s.rows = [] := List.eq_nil_iff_forall_not_mem.mpr fun b _ => Fin.elim0 b.pivot
  have hr : r = 0 := by simpa [he] using hs.1.symm
  exact ⟨⟨Vector.ofFn (fun _ => zero E), by simp [update, he, reduce, findPivot, Meter.bind]⟩, hr⟩

private theorem padSet (rows : List (Row E D r)) :
    rowSet (rows.map pad) = rowSet rows := by
  ext x
  simp only [rowSet, Set.mem_ofPred_eq, List.mem_map]
  constructor
  · rintro ⟨_, ⟨b, hb, rfl⟩, h⟩
    exact ⟨b, hb, h⟩
  · rintro ⟨b, hb, h⟩
    exact ⟨pad b, ⟨b, hb, rfl⟩, h⟩

private theorem extend_correct (s : State E D r) (w : Vector (Code E) D)
    (a : Accumulator E D r) (p : {i : Fin D // vectorValue a.1 i ≠ 0})
    (hs : Valid s)
    (he : vectorValue a.1 + combination (vectorValue ∘ s.columns) (vectorValue a.2) =
      vectorValue w)
    (hz : ∀ row ∈ s.rows, vectorValue a.1 row.pivot = 0) :
    Correct s w (.inserted (extend s w a p).1) := by
  let u := (inv a.1[p.1] p.2).1
  let v := (tabulate fun i => mul u a.1[i]).1
  let c := (tabulate fun i => (neg a.2[i]).bind fun x => mul u x).1
  let row : Row E D (r + 1) :=
    ⟨p.1, v, Vector.ofFn (Fin.lastCases u fun j => c[j])⟩
  let cols : Fin (r + 1) → Vector (Code E) D := Fin.lastCases w s.columns
  let next : State E D (r + 1) := ⟨cols, s.rows.map pad ++ [row]⟩
  change Valid next ∧ next.columns = _
  refine ⟨?_, rfl⟩
  obtain ⟨hlen, hind, hrow, htri, hspan⟩ := hs
  have hscale : vectorValue row.column = value u • vectorValue a.1 := by
    ext i
    simp [row, v, tabulate, vectorValue]
  have hp := p.2
  have hunit : value u * vectorValue a.1 p.1 = 1 := by
    have hInv : value u = (vectorValue a.1 p.1)⁻¹ :=
      value_inv a.1[p.1] (show value a.1[p.1] ≠ 0 from p.2)
    rw [hInv, inv_mul_cancel₀ hp]
  have hcolOld (j : Fin r) : cols j.castSucc = s.columns j := by
    simp [cols]
  have hcolNew : cols (Fin.last r) = w := by simp [cols]
  have hnewPivot : vectorValue row.column row.pivot = 1 := by
    rw [hscale]
    exact hunit
  have hnewTransform :
      vectorValue row.column = combination (vectorValue ∘ cols) (vectorValue row.transform) := by
    ext i
    rw [hscale, combination_apply, Fin.sum_univ_castSucc]
    have hcoeff (j : Fin r) :
        vectorValue row.transform j.castSucc = -(value u * vectorValue a.2 j) := by
      change vectorValue (Vector.ofFn (Fin.lastCases u (fun j => c[j]))) j.castSucc = _
      rw [vectorValue_ofFn, Fin.lastCases_castSucc]
      simp [c, tabulate, vectorValue]
    have hlast : vectorValue row.transform (Fin.last r) = value u := by
      change vectorValue (Vector.ofFn (Fin.lastCases u (fun j => c[j]))) (Fin.last r) = _
      rw [vectorValue_ofFn, Fin.lastCases_last]
    simp only [hcoeff, hlast, Function.comp_apply, hcolOld, hcolNew, Pi.smul_apply, smul_eq_mul]
    have hi := congrFun he i
    simp only [Pi.add_apply, combination_apply, Function.comp_apply] at hi
    rw [← hi]
    simp only [neg_mul, mul_assoc, Finset.sum_neg_distrib, ← Finset.mul_sum]
    ring
  have hnewZero (b : Row E D r) (hb : b ∈ s.rows) :
      vectorValue row.column b.pivot = 0 := by
    rw [hscale]
    simp [hz b hb]
  have hresidualOutside : vectorValue a.1 ∉ Submodule.span K (rowSet s.rows) := by
    intro h
    have heq := span_separated s.rows (fun b hb => (hrow b hb).1) htri _ h hz
    exact hp (congrFun heq p.1)
  have hwOutside : vectorValue w ∉ Submodule.span K (Set.range (vectorValue ∘ s.columns)) := by
    intro hw
    have hh := Submodule.span_le.mpr (Set.range_subset_iff.mpr hspan) hw
    have hcomb := combination_mem _ hspan (vectorValue a.2)
    exact hresidualOutside (by
      have hd := Submodule.sub_mem _ hh hcomb
      rwa [← he, add_sub_cancel_right] at hd)
  have hsnoc : vectorValue ∘ cols = Fin.snoc (vectorValue ∘ s.columns) (vectorValue w) := by
    ext j i
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simp [hcolNew]
    · simp [hcolOld]
  have hset : rowSet next.rows = insert (vectorValue row.column) (rowSet s.rows) := by
    ext x
    change x ∈ rowSet (s.rows.map pad ++ [row]) ↔ _
    have hadd (ys : List (Row E D (r + 1))) :
        rowSet (ys ++ [row]) = insert (vectorValue row.column) (rowSet ys) := by
      ext y
      simp [rowSet, List.mem_append, or_and_right, exists_or, eq_comm, or_comm]
    rw [hadd, padSet]
  have hspanOld : Submodule.span K (rowSet s.rows) ≤ Submodule.span K (rowSet next.rows) := by
    rw [hset]
    exact Submodule.span_mono (Set.subset_insert _ _)
  refine ⟨by simp [next, hlen], ?_, ?_, ?_, ?_⟩
  · change LinearIndependent K (vectorValue ∘ cols)
    rw [hsnoc, linearIndependent_finSnoc]
    exact ⟨hind, hwOutside⟩
  · intro b hb
    change b ∈ s.rows.map pad ++ [row] at hb
    rcases List.mem_append.mp hb with hb | hb
    · obtain ⟨b, hbOld, rfl⟩ := List.mem_map.mp hb
      refine ⟨(hrow b hbOld).1, ?_⟩
      change vectorValue b.column = combination (vectorValue ∘ cols) (vectorValue (pad b).transform)
      ext i
      rw [congrFun (hrow b hbOld).2 i, combination_apply, combination_apply, Fin.sum_univ_castSucc]
      simp [pad, hcolOld]
      rfl
    · have eq := List.mem_singleton.mp hb
      subst b
      exact ⟨hnewPivot, hnewTransform⟩
  · change (s.rows.map pad ++ [row]).Pairwise _
    rw [List.pairwise_append, List.pairwise_map]
    refine ⟨htri, List.pairwise_singleton _ _, ?_⟩
    intro b hb a ha
    obtain ⟨b, hbOld, rfl⟩ := List.mem_map.mp hb
    rw [List.mem_singleton.mp ha]
    exact hnewZero b hbOld
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change vectorValue (cols (Fin.last r)) ∈ _
      rw [hcolNew, ← he]
      apply Submodule.add_mem
      · have hm : vectorValue row.column ∈ Submodule.span K (rowSet next.rows) := by
          rw [hset]
          exact Submodule.subset_span (Set.mem_insert _ _)
        have hm' := Submodule.smul_mem _ (vectorValue a.1 p.1) hm
        rwa [hscale, smul_smul, mul_comm _ (value u), hunit, one_smul] at hm'
      · exact hspanOld (combination_mem _ hspan _)
    · change vectorValue (cols j.castSucc) ∈ _
      rw [hcolOld]
      exact hspanOld (hspan j)

/-- Insert a represented column, returning its dependence coefficients or the
extended state together with the scalar operation count. -/
def insertColumn : updateType := @update

theorem update_correct : updateSpec := by
  intro K _ E D r s w hs
  unfold update
  simp only [bind_value]
  generalize ha : (reduce s.rows (w, Vector.ofFn fun _ => zero E)).1 = a
  have hEq : vectorValue a.1 + combination (vectorValue ∘ s.columns) (vectorValue a.2) =
      vectorValue w := by
    have hh := reduce_equation (vectorValue ∘ s.columns) s.rows
      (fun b hb => (hs.2.2.1 b hb).2) (w, Vector.ofFn fun _ => zero E)
    have hc : combination (vectorValue ∘ s.columns) (vectorValue (Vector.ofFn (n := r) fun _ => zero E)) = 0 := by
      ext i
      simp [combination_apply]
    rw [ha] at hh
    simpa only [hc, add_zero] using hh
  cases hp : (findPivot a.1 (List.finRange D)).1 with
  | none =>
    have hzero : vectorValue a.1 = 0 := by
      ext i
      exact findPivot_none _ _ hp i (List.mem_finRange i)
    simpa [Correct, hzero] using hEq.symm
  | some p =>
    apply extend_correct s w a p hs hEq
    rw [← ha]
    exact reduce_pivot_zero s.rows (fun b hb => (hs.2.2.1 b hb).1) hs.2.2.2.1 _

end JointGeometry.GEO02.IncrementalLinear
