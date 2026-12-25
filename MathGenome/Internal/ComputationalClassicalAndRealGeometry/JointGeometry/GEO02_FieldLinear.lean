import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_FieldLinear
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_IncrementalLinear
import Batteries.Tactic.OpenPrivate

namespace JointGeometry.GEO02.FieldLinear

open IncrementalLinear
open private value_zero value_neg from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_IncrementalLinear

variable {K : Type*} [Field K] {E : EffectiveField K} {D n : ℕ}

def compute : analyzeType := @analyze

def solveSystem : solveType := @solve

private theorem matrix_apply (A : CodedMatrix E D n) (x : Fin n → K) :
    (matrix A).mulVecLin x = combination (vectorValue ∘ A) x := by
  ext i
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, matrix, combination,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

@[simp] private theorem value_one : value (one E) = 1 := by
  simp [one, value, ScalarCoding.value, E.one_correct]

@[simp] private theorem scatter_accepted (a : Analysis E D n) (c : Vector (Code E) a.rank)
    (i : Fin a.rank) :
    vectorValue (scatter a c) (a.accepted i) = vectorValue c i := by
  simp [vectorValue, scatter, Analysis.accepted]

@[simp] private theorem scatter_rejected (a : Analysis E D n) (c : Vector (Code E) a.rank)
    (i : Fin a.nullity) :
    vectorValue (scatter a c) (a.rejected i) = 0 := by
  simp [vectorValue, scatter, Analysis.rejected, value_zero]

private theorem vector_ofFn (f : Fin n → Code E) (i : Fin n) :
    vectorValue (Vector.ofFn f) i = value (f i) :=
  congrArg value (Vector.getElem_ofFn i.isLt)

@[simp] private theorem pad_old (v : Vector (Code E) n) (i : Fin n) :
    vectorValue (padRelation v) i.castSucc = vectorValue v i := by
  rw [padRelation, vector_ofFn]
  rw [Fin.lastCases_castSucc]
  rfl

@[simp] private theorem pad_last (v : Vector (Code E) n) :
    vectorValue (padRelation v) (Fin.last n) = 0 := by
  rw [padRelation, vector_ofFn]
  rw [Fin.lastCases_last, value_zero]

@[simp] private theorem new_old (a : Analysis E D n) (c : Vector (Code E) a.rank) (i : Fin n) :
    vectorValue (newRelation a c) i.castSucc = -vectorValue (scatter a c) i := by
  rw [newRelation, vector_ofFn]
  rw [Fin.lastCases_castSucc, value_neg]
  rfl

@[simp] private theorem new_last (a : Analysis E D n) (c : Vector (Code E) a.rank) :
    vectorValue (newRelation a c) (Fin.last n) = 1 := by
  rw [newRelation, vector_ofFn]
  rw [Fin.lastCases_last, value_one]

private theorem split_sum {M : Type*} [AddCommMonoid M] (a : Analysis E D n) (f : Fin n → M) :
    ∑ j, f j = (∑ i, f (a.accepted i)) + ∑ i, f (a.rejected i) := by
  rw [← a.partition.symm.sum_comp f, Fintype.sum_sum_type]
  rfl

private theorem scatter_combination (A : CodedMatrix E D n) (a : Analysis E D n)
    (h : ∀ i, a.state.columns i = A (a.accepted i)) (c : Vector (Code E) a.rank) :
    (matrix A).mulVecLin (vectorValue (scatter a c)) =
      combination (vectorValue ∘ a.state.columns) (vectorValue c) := by
  rw [matrix_apply]
  unfold combination
  rw [split_sum a]
  simp [h]

private structure ScanInvariant (A : CodedMatrix E D n) (a : Analysis E D n) : Prop where
  valid : Valid a.state
  columns : ∀ i, a.state.columns i = A (a.accepted i)
  kernel : ∀ j, (matrix A).mulVecLin (vectorValue (a.relations j)) = 0
  coordinates : ∀ i j, vectorValue (a.relations i) (a.rejected j) = if i = j then 1 else 0

private theorem pad_kernel {A : CodedMatrix E D (n + 1)} {v : Vector (Code E) n}
    (h : (matrix (A ∘ Fin.castSucc)).mulVecLin (vectorValue v) = 0) :
    (matrix A).mulVecLin (vectorValue (padRelation v)) = 0 := by
  rw [matrix_apply, combination, Fin.sum_univ_castSucc]
  rw [matrix_apply, combination] at h
  simpa using h

private theorem reject_coordinates (a : Analysis E D n) (c : Vector (Code E) a.rank)
    (h : ∀ i j, vectorValue (a.relations i) (a.rejected j) = if i = j then 1 else 0)
    (i j : Fin (a.nullity + 1)) :
    vectorValue (Fin.lastCases (newRelation a c) (padRelation ∘ a.relations) i)
      ((appendRejected a.partition).symm (.inr j)) = if i = j then 1 else 0 := by
  have old (j : Fin a.nullity) :
      (appendRejected a.partition).symm (.inr j.castSucc) = (a.rejected j).castSucc := by
    simp [appendRejected, Analysis.rejected]
  have last : (appendRejected a.partition).symm (.inr (Fin.last a.nullity)) = Fin.last n := by
    simp [appendRejected]
  refine Fin.lastCases ?_ (fun i' => ?_) i <;>
    refine Fin.lastCases ?_ (fun j' => ?_) j
  · rw [last, Fin.lastCases_last, new_last, ite_eq_left rfl]
  · rw [old, Fin.lastCases_last, new_old, scatter_rejected, neg_zero]
    simp [eq_comm]
  · rw [last, Fin.lastCases_castSucc, Function.comp_apply, pad_last]
    simp
  · rw [old, Fin.lastCases_castSucc, Function.comp_apply, pad_old]
    simpa only [Fin.castSucc_inj] using h i' j'

private theorem advance_invariant (A : CodedMatrix E D (n + 1)) (a : Analysis E D n)
    (ha : ScanInvariant (A ∘ Fin.castSucc) a) (res : Result E D a.rank)
    (hr : Correct a.state (A (Fin.last n)) res) :
    ScanInvariant A (advance a res) := by
  cases res with
  | inserted next =>
    obtain ⟨hn, hcol⟩ := hr
    refine ⟨hn, ?_, fun j => pad_kernel (ha.kernel j), ?_⟩
    · intro i
      change next.columns i = A ((appendAccepted a.partition).symm (.inl i))
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [hcol, appendAccepted]
      · simpa [hcol, appendAccepted, Analysis.accepted] using ha.columns j
    · intro i j
      have h := ha.coordinates i j
      rw [← pad_old (a.relations i) (a.rejected j)] at h
      exact h
  | dependent c =>
    change vectorValue (A (Fin.last n)) =
      combination (vectorValue ∘ a.state.columns) (vectorValue c) at hr
    refine ⟨ha.valid, ha.columns, ?_, ?_⟩
    · intro j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simp only [advance, Fin.lastCases_last]
        have hb := scatter_combination (A ∘ Fin.castSucc) a ha.columns c
        rw [← hb] at hr
        rw [matrix_apply, combination, Fin.sum_univ_castSucc]
        rw [matrix_apply, combination] at hr
        simp only [new_old, new_last, Function.comp_apply, neg_smul, one_smul,
          Finset.sum_neg_distrib]
        rw [hr]
        simp only [Function.comp_apply, neg_add_cancel]
      · change (matrix A).mulVecLin
          (vectorValue (Fin.lastCases (newRelation a c) (padRelation ∘ a.relations) i.castSucc)) = 0
        simpa only [Fin.lastCases_castSucc, Function.comp_apply] using pad_kernel (A := A) (ha.kernel i)
    · exact reject_coordinates a c ha.coordinates

private theorem scan_invariant (A : CodedMatrix E D n) : ScanInvariant A (analyze A) := by
  induction n with
  | zero =>
    change ScanInvariant A (emptyAnalysis E D)
    exact ⟨empty_valid E D, fun i => i.elim0, fun j => j.elim0, fun i => i.elim0⟩
  | succ n ih =>
    rw [analyze]
    exact advance_invariant A _ (ih _) _ (update_correct _ _ (ih _).valid)

@[simp] private theorem matrix_col (A : CodedMatrix E D n) (i : Fin n) :
    (matrix A).col i = vectorValue (A i) := rfl

private theorem accepted_independent {A : CodedMatrix E D n} {a : Analysis E D n}
    (h : ScanInvariant A a) : LinearIndependent K (fun i => (matrix A).col (a.accepted i)) := by
  have hh := h.valid.2.1
  simpa [Function.comp_def, h.columns] using hh

private theorem accepted_evaluation (A : CodedMatrix E D n) (a : Analysis E D n)
    {x : Fin n → K} (hx : ∀ j, x (a.rejected j) = 0) :
    (matrix A).mulVecLin x = ∑ i, x (a.accepted i) • (matrix A).col (a.accepted i) := by
  rw [matrix_apply, combination, split_sum a]
  simp [hx]

private theorem relation_sum_coordinate {A : CodedMatrix E D n} {a : Analysis E D n}
    (h : ScanInvariant A a) (c : Fin a.nullity → K) (j : Fin a.nullity) :
    (∑ i, c i • vectorValue (a.relations i)) (a.rejected j) = c j := by
  simp [Finset.sum_apply, h.coordinates, mul_ite]

private theorem relations_independent {A : CodedMatrix E D n} {a : Analysis E D n}
    (h : ScanInvariant A a) : LinearIndependent K (vectorValue ∘ a.relations) := by
  refine Fintype.linearIndependent_iff.mpr fun c hc j => ?_
  rw [← relation_sum_coordinate h c j]
  exact congrFun hc (a.rejected j)

/-- Subtract the linear combination of recorded relations with coefficients given
by the rejected coordinates of the input. The remainder has only accepted coordinates. -/
private theorem remove_rejected {A : CodedMatrix E D n} {a : Analysis E D n}
    (h : ScanInvariant A a) (x : Fin n → K) :
    ∃ z ∈ Submodule.span K (Set.range (vectorValue ∘ a.relations)),
      (∀ j, (x - z) (a.rejected j) = 0) ∧
      (matrix A).mulVecLin (x - z) = (matrix A).mulVecLin x := by
  let c : Fin a.nullity → K := fun j => x (a.rejected j)
  let z := ∑ i, c i • vectorValue (a.relations i)
  refine ⟨z, ?_, ?_, ?_⟩
  · exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · intro j
    change x (a.rejected j) - (∑ i, c i • vectorValue (a.relations i)) (a.rejected j) = 0
    rw [relation_sum_coordinate h c j]
    exact sub_self _
  · simp only [z, map_sub, map_sum, map_smul, h.kernel, smul_zero, Finset.sum_const_zero, sub_zero]

private theorem columns_span {A : CodedMatrix E D n} {a : Analysis E D n}
    (h : ScanInvariant A a) :
    Submodule.span K (Set.range (fun i => (matrix A).col (a.accepted i))) =
      LinearMap.range (matrix A).mulVecLin := by
  apply le_antisymm
  · rw [Matrix.range_mulVecLin]
    exact Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨a.accepted i, rfl⟩)
  · rintro _ ⟨x, rfl⟩
    obtain ⟨z, _, hz, he⟩ := remove_rejected h x
    rw [← he, accepted_evaluation A a hz]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

private theorem relations_span {A : CodedMatrix E D n} {a : Analysis E D n}
    (h : ScanInvariant A a) :
    Submodule.span K (Set.range (vectorValue ∘ a.relations)) =
      LinearMap.ker (matrix A).mulVecLin := by
  apply le_antisymm
  · exact Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact h.kernel j)
  · intro x hx
    obtain ⟨z, hz, hvanish, he⟩ := remove_rejected h x
    rw [LinearMap.mem_ker] at hx
    rw [hx, accepted_evaluation A a hvanish] at he
    have hi := accepted_independent h
    rw [Fintype.linearIndependent_iff] at hi
    have hzero : ∀ i, (x - z) (a.accepted i) = 0 :=
      hi (fun i => (x - z) (a.accepted i)) he
    have hxz : x - z = 0 := by
      funext j
      obtain ⟨u, rfl⟩ := a.partition.symm.surjective j
      cases u with
      | inl i => exact hzero i
      | inr i => exact hvanish i
    rwa [sub_eq_zero.mp hxz]

theorem analyze_correct : analyzeSpec := by
  intro K _ E D n A
  have h := scan_invariant A
  have hi := accepted_independent h
  have hs := columns_span h
  refine ⟨?_, hi, hs, relations_independent h, relations_span h, h.coordinates⟩
  rw [Matrix.rank, ← hs, finrank_span_eq_card hi, Fintype.card_fin]

theorem solve_correct : solveSpec := by
  intro K _ E D n A b
  let a := analyze A
  have h : ScanInvariant A a := scan_invariant A
  have hb := update_correct a.state b h.valid
  change (match solveWith a b with
    | some x => (matrix A).mulVecLin (vectorValue x) = vectorValue b
    | none => ∀ x : Fin n → K, (matrix A).mulVecLin x ≠ vectorValue b)
  cases hres : (update a.state b).1 with
  | dependent c =>
    rw [hres] at hb
    simp only [solveWith, hres]
    change vectorValue b = combination (vectorValue ∘ a.state.columns) (vectorValue c) at hb
    exact (scatter_combination A a h.columns c).trans hb.symm
  | inserted next =>
    rw [hres] at hb
    simp only [solveWith, hres]
    obtain ⟨hv, hc⟩ := hb
    have hind := (linearIndependent_finSucc'.mp hv.2.1).2
    have hlast : (vectorValue ∘ next.columns) (Fin.last a.rank) = vectorValue b := by
      simp [hc]
    have hinit : Fin.init (vectorValue ∘ next.columns) =
        (fun i => (matrix A).col (a.accepted i)) := by
      funext i
      simp [Fin.init, hc, h.columns]
    rw [hlast, hinit, columns_span h] at hind
    exact fun x hx => hind ⟨x, hx⟩

end JointGeometry.GEO02.FieldLinear
