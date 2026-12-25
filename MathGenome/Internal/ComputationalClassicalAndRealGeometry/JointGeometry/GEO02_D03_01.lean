import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_01
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_01_Matrix
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C01_01
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_FieldLinear
import Batteries.Tactic.OpenPrivate

namespace JointGeometry.BoundedIdeal

open MonomialCount Coded
open GEO02.IncrementalLinear (Code value vectorValue)
open scoped Matrix

open private sparse_nodup support_record record_support from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C01_01_Storage
open private degree_eq_sum column_mem from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_01_Matrix
open private value_zero value_add value_mul from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_IncrementalLinear

abbrev solveBounded : Coded.Specs.solveType := Coded.solve
abbrev boundedMultiplierTerms : Coded.Specs.termsType := Coded.multiplierTerms
abbrev verifyBounded : Coded.Specs.verifyType := Coded.verify

theorem boundedWitnessDescends : Specs.descends := descends

variable {k : Type*} [Field k] {n s : ℕ} {E : EffectiveField k} {order : StorageOrder n}

private theorem box_nodup (b : Exponent n) : (boxExponents b).Nodup := by
  apply (boxExponents_pairwise_lex b).nodup

private theorem rows_nodup (n B : ℕ) : (rowKeys n B).Nodup :=
  (box_nodup _).filter _

private theorem mem_rows (B : ℕ) (a : Exponent n) :
    a ∈ rowKeys n B ↔ a ∈ exponentsUpTo n B := by
  rw [rowKeys, List.mem_filter, mem_boxExponents, memExponentsUpTo]
  simp only [decide_eq_true_eq]
  exact ⟨And.right, fun h => ⟨fun i => (Finset.single_le_sum
    (f := a) (fun j _ => Nat.zero_le (a j)) (Finset.mem_univ i)).trans h, h⟩⟩

private theorem generators_nodup (B d n : ℕ) : (generatorKeys B d n).Nodup := by
  unfold generatorKeys
  split
  · exact rows_nodup _ _
  · simp

private theorem mem_generators (B d : ℕ) (a : Exponent n) :
    a ∈ generatorKeys B d n ↔ exponentDegree a + d ≤ B := by
  unfold generatorKeys
  split
  · rw [mem_rows, memExponentsUpTo]
    omega
  · simp only [List.not_mem_nil, false_iff]
    omega

private theorem columns_nodup (B : ℕ) (f : Fin s → SparseStorage n) :
    (columnKeys B f).Nodup := by
  rw [columnKeys, List.nodup_flatMap]
  constructor
  · intro i _
    exact (generators_nodup _ _ _).map (fun _ _ h => congrArg Prod.snd h)
  · apply (List.nodup_finRange _).imp
    intro i j hij
    change List.Disjoint (_ : List (Fin s × Exponent n)) _
    rw [List.disjoint_left]
    intro c hi hj
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hi
    obtain ⟨b, _, eq⟩ := List.mem_map.mp hj
    exact hij (congrArg Prod.fst eq).symm

private theorem mem_columns (B : ℕ) (f : Fin s → SparseStorage n) (i : Fin s)
    (a : Exponent n) :
    (i, a) ∈ columnKeys B f ↔ a ∈ generatorKeys B (degree (f i)) n := by
  simp [columnKeys, List.mem_flatMap, List.mem_map, Prod.mk.injEq]

private theorem degree_le_iff (p : SparseStorage n) (B : ℕ) :
    degree p ≤ B ↔ ∀ e ∈ p, exponentDegree e.1 ≤ B := by
  induction p with
  | nil => simp [degree]
  | cons e es ih =>
    change max (exponentDegree e.1) (degree es) ≤ B ↔ _
    rw [max_le_iff, ih]
    simp only [List.forall_mem_cons]

private theorem toFinsupp_eq (a : Exponent n) : Exponent.toFinsupp a = exponent a := by
  ext i
  rfl

private theorem totalDegree_eq (p : Input E order) :
    (polynomial p).totalDegree = degree p.val := by
  have hn := sparse_nodup p.property
  apply Nat.le_antisymm
  · apply Finset.sup_le
    intro a ha
    obtain ⟨e, he, heq, _⟩ := support_record E.toEffectiveRing hn ha
    rw [← heq, toFinsupp_eq, degree_eq_sum]
    exact (degree_le_iff _ _).mp le_rfl e he
  · apply (degree_le_iff _ _).mpr
    intro e he
    have h := MvPolynomial.le_totalDegree
      (record_support E.toEffectiveRing hn he (p.property.2 e he).2)
    rwa [toFinsupp_eq, degree_eq_sum] at h

private theorem coeff_value (p : Input E order) (a : Exponent n) :
    value (coeffCode p a) = (polynomial p).coeff (exponent a) := by
  rw [← toFinsupp_eq]
  exact (GEO02.Arithmetic.coefficientExact E.toEffectiveRing order p.val a p.property).2

private noncomputable def listEquiv {α : Type*} {l : List α} {p : α → Prop}
    (hn : l.Nodup) (hm : ∀ a, a ∈ l ↔ p a) : Fin l.length ≃ Subtype p :=
  Equiv.ofBijective (fun i => ⟨l.get i, (hm _).mp (List.get_mem _ _)⟩) (by
    constructor
    · intro i j h
      exact hn.get_inj_iff.mp (congrArg Subtype.val h)
    · intro a
      obtain ⟨i, hi⟩ := List.mem_iff_get.mp ((hm _).mpr a.property)
      exact ⟨i, Subtype.ext hi⟩)

private noncomputable def rowEquiv (n B : ℕ) : Fin (rowKeys n B).length ≃ Row n B :=
  listEquiv (rows_nodup n B) (mem_rows B)

private theorem mem_generator_column (B : ℕ) (f : Input E order) (a : Exponent n) :
    a ∈ generatorKeys B (degree f.val) n ↔ a ∈ columnExponents B (polynomial f) := by
  rw [mem_generators, column_mem, totalDegree_eq]

private noncomputable def columnEquiv (B : ℕ) (f : Fin s → Input E order) :
    Columns B f ≃ Col B (fun i => polynomial (f i)) :=
  (listEquiv (columns_nodup B _) (fun c =>
    (mem_columns B _ c.1 c.2).trans (mem_generator_column B (f c.1) c.2))).trans
    { toFun := fun c => ⟨c.val.1, c.val.2, c.property⟩
      invFun := fun c => ⟨(c.1, c.2.val), c.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

private theorem length_eq_card {α : Type*} [DecidableEq α] {l : List α} {t : Finset α}
    (hn : l.Nodup) (hm : ∀ a, a ∈ l ↔ a ∈ t) : l.length = t.card := by
  have h : l.toFinset = t := Finset.ext fun a => (List.mem_toFinset).trans (hm a)
  rw [← h, List.toFinset_card_of_nodup hn]

theorem codedMatrixCounts : Coded.Specs.counts := by
  constructor
  · intro n B
    rw [length_eq_card (rows_nodup n B) (mem_rows B), cardExponentsUpTo]
  · intro k _ n s E order B f i
    dsimp only
    let l := (columnKeys B (fun j => (f j).val)).filter fun c => decide (c.1 = i)
    let t := (columnExponents B (polynomial (f i))).map
      ⟨(i, ·), fun _ _ h => congrArg Prod.snd h⟩
    have eq : l.length = t.card := by
      apply length_eq_card ((columns_nodup B _).filter _)
      rintro ⟨j, a⟩
      change (j, a) ∈ l ↔ (j, a) ∈ t
      simp only [l, t, List.mem_filter, decide_eq_true_eq, Finset.mem_map]
      constructor
      · rintro ⟨hm, rfl⟩
        exact ⟨a, (mem_generator_column B _ _).mp ((mem_columns B _ _ _).mp hm), rfl⟩
      · rintro ⟨b, hb, he⟩
        change (i, b) = (j, a) at he
        cases he
        exact ⟨(mem_columns B _ _ _).mpr ((mem_generator_column B _ _).mpr hb), rfl⟩
    rw [eq, Finset.card_map, columnCount]

private theorem matrix_decode (B : ℕ) (f : Fin s → Input E order) :
    GEO02.FieldLinear.matrix (Coded.matrix B f) =
      (coefficientMatrix B (fun i => polynomial (f i))).submatrix
        (rowEquiv n B) (columnEquiv B f) := by
  ext r j
  let a := (rowKeys n B).get r
  let c := (columnKeys B (fun i => (f i).val)).get j
  change value ((Coded.matrix B f j)[r.val]) = _
  rw [Coded.matrix, Vector.getElem_ofFn]
  change value (if ∀ t, c.2 t ≤ a t then _ else _) =
    if ∀ t, c.2 t ≤ a t then (polynomial (f c.1)).coeff (exponent fun t => a t - c.2 t) else 0
  split
  · exact coeff_value _ _
  · exact value_zero

private theorem target_decode (B : ℕ) (h : Input E order) :
    vectorValue (target B h) = targetVector (polynomial h) ∘ rowEquiv n B := by
  funext r
  change value ((target B h)[r.val]) = (polynomial h).coeff (exponent ((rowKeys n B).get r))
  rw [target, Vector.getElem_ofFn, coeff_value]

private theorem decode_eq_multipliers (B : ℕ) (f : Fin s → Input E order) (x : Solution B f) :
    decode B f x = multipliers (vectorValue x ∘ (columnEquiv B f).symm) := by
  classical
  funext i
  let keys := columnKeys B (fun j => (f j).val)
  let e := columnEquiv B f
  let g : Col B (fun j => polynomial (f j)) → Poly k n :=
    fun c => if c.1 = i then MvPolynomial.monomial (exponent c.2.val)
      ((vectorValue x ∘ e.symm) c) else 0
  have hnd := (List.nodup_finRange keys.length).filter (fun j => decide ((keys.get j).1 = i))
  rw [decode, multiplierTerms, List.map_map, ← List.sum_toFinset _ hnd, List.toFinset_filter,
    List.toFinset_finRange, Finset.sum_filter]
  calc
    _ = ∑ j, g (e j) := by
      apply Finset.sum_congr rfl
      intro j _
      have hkey : ((e j).1, (e j).2.val) = keys.get j := rfl
      rw [← hkey]
      simp [g, vectorValue]; rfl
    _ = ∑ c, g c := e.sum_comp g
    _ = _ := by
      rw [Fintype.sum_sigma]
      simp [g, multipliers, e]

private theorem equation_reindex (B : ℕ) (f : Fin s → Input E order) (h : Input E order)
    (x : Columns B f → k) :
    GEO02.FieldLinear.matrix (Coded.matrix B f) *ᵥ x = vectorValue (target B h) ↔
      coefficientMatrix B (fun i => polynomial (f i)) *ᵥ
        (x ∘ (columnEquiv B f).symm) = targetVector (polynomial h) := by
  rw [matrix_decode, target_decode, Matrix.submatrix_mulVec_equiv]
  constructor
  · intro hh
    funext r
    simpa [Function.comp_def] using congrFun hh ((rowEquiv n B).symm r)
  · exact fun hh => congrArg (fun v => v ∘ rowEquiv n B) hh

private theorem equation_iff_witness (B : ℕ) (f : Fin s → Input E order) (h : Input E order)
    (x : Solution B f) (hh : degree h.val ≤ B) :
    GEO02.FieldLinear.matrix (Coded.matrix B f) *ᵥ vectorValue x = vectorValue (target B h) ↔
      IsWitness B (fun i => polynomial (f i)) (polynomial h) (decode B f x) := by
  rw [decode_eq_multipliers, equation_reindex]
  exact reconstruct B _ _ _ (by rwa [totalDegree_eq])

theorem solveBoundedCorrect : Coded.Specs.solveCorrect := by
  intro k _ n s E order B f h hnonzero
  have hiff := witnessIff B _ (polynomial h) hnonzero
  rw [← Matrix.range_mulVecLin, LinearMap.mem_range] at hiff
  by_cases hh : degree h.val ≤ B
  · have hcorrect := GEO02.FieldLinear.solve_correct (Coded.matrix B f) (target B h)
    unfold Coded.solve
    rw [ite_eq_left hh]
    cases hx : GEO02.FieldLinear.solve (Coded.matrix B f) (target B h) with
    | none =>
      rw [hx] at hcorrect
      intro hv
      obtain ⟨_, y, hy⟩ := hiff.mp hv
      let e := columnEquiv B f
      apply hcorrect (y ∘ e)
      apply (equation_reindex B f h _).mpr
      simpa [e, Function.comp_assoc, Matrix.mulVecLin_apply] using hy
    | some x =>
      rw [hx] at hcorrect
      exact (equation_iff_witness B f h x hh).mp hcorrect
  · unfold Coded.solve
    rw [ite_eq_right hh]
    exact fun hv => hh (totalDegree_eq h ▸ (hiff.mp hv).1)

private theorem dot_fold {ι : Type*} (l : List ι) (a b : ι → Code E) :
    value (l.foldr
      (fun j acc => (GEO02.IncrementalLinear.add (GEO02.IncrementalLinear.mul (a j) (b j)).1 acc).1)
      (GEO02.IncrementalLinear.zero E)) =
        (l.map fun j => value (a j) * value (b j)).sum := by
  induction l with
  | nil => exact value_zero
  | cons j l ih => simp only [List.foldr_cons, List.map_cons, List.sum_cons, value_add, value_mul, ih]

theorem verifyBoundedCorrect : Coded.Specs.verifyCorrect := by
  intro k _ n s E order B f h x
  let A := Coded.matrix B f
  let b := target B h
  let c (r : Fin (rowKeys n B).length) :=
    (List.finRange (columnKeys B (fun i => (f i).val)).length).foldr
      (fun j acc => (GEO02.IncrementalLinear.add
        (GEO02.IncrementalLinear.mul (A j)[r] x[j]).1 acc).1)
      (GEO02.IncrementalLinear.zero E)
  have hv (r : Fin (rowKeys n B).length) :
      value (c r) = (GEO02.FieldLinear.matrix A *ᵥ vectorValue x) r := by
    dsimp only [c]
    rw [dot_fold, ← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange]
    rfl
  unfold Coded.verify
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_finRange, true_implies]
  change (degree h.val ≤ B ∧ ∀ r,
    (E.equal.run ((c r).val, b[r].val) ⟨(c r).property, b[r].property⟩).val = true) ↔ _
  have he (r : Fin (rowKeys n B).length) :
      (E.equal.run ((c r).val, b[r].val) ⟨(c r).property, b[r].property⟩).val = true ↔
        (GEO02.FieldLinear.matrix A *ᵥ vectorValue x) r = vectorValue b r := by
    rw [(E.equal.run _ _).property]
    change value (c r) = value b[r] ↔ _
    rw [hv]
    rfl
  simp only [he]
  constructor
  · intro ⟨hh, heq⟩
    exact (equation_iff_witness B f h x hh).mp (funext heq)
  · intro hw
    have hh := (checkWitnessOnRows _ _ _).mp hw |>.1
    rw [totalDegree_eq] at hh
    exact ⟨hh, congrFun ((equation_iff_witness B f h x hh).mpr hw)⟩

end JointGeometry.BoundedIdeal
