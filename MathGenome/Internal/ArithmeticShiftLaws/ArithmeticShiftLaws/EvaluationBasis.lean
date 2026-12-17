import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.EvaluationBasis
import Mathlib.LinearAlgebra.Dual.Lemmas

namespace ArithmeticShiftLaws

open Function Set Submodule
open scoped Matrix

private theorem exists_independent_selection {I M : Type*} [AddCommGroup M] [Module ℂ M]
    (v : I → M) (n : ℕ) (hn : (n : Cardinal) ≤ Module.rank ℂ (span ℂ (range v))) :
    ∃ a : Fin n ↪ I, LinearIndependent ℂ (v ∘ a) := by
  obtain ⟨s, hs, hspan, hli⟩ := exists_linearIndependent ℂ (range v)
  rw [← hspan, rank_span_set hli] at hn
  obtain ⟨b⟩ : Nonempty (Fin n ↪ s) := Cardinal.lift_mk_le'.mp (by simpa using hn)
  have hmem (i : Fin n) : (b i : M) ∈ range v := hs (b i).property
  choose a ha using hmem
  have hselected : LinearIndependent ℂ (v ∘ a) := by
    convert hli.comp b b.injective using 1
    exact funext ha
  exact ⟨⟨a, Injective.of_comp hselected.injective⟩, hselected⟩

theorem exists_invertible_evaluation {X : Type*} {n : ℕ} (f : Fin n → X → ℂ)
    (hf : LinearIndependent ℂ f) :
    ∃ x : Fin n ↪ X, (Matrix.of (fun i j ↦ f j (x i))).det ≠ 0 := by
  classical
  let row : X → Fin n → ℂ := fun x j ↦ f j x
  -- A functional annihilating the evaluation rows would give a relation among the functions.
  have hspan : span ℂ (range row) = ⊤ := by
    by_contra h
    obtain ⟨L, hL, hvanish⟩ := (span ℂ (range row)).exists_dual_map_eq_bot_of_lt_top
      (lt_top_iff_ne_top.mpr h) inferInstance
    let b := Pi.basisFun ℂ (Fin n)
    let c : Fin n → ℂ := fun i ↦ L (b i)
    have hrow (x : X) : L (row x) = 0 := by
      have hx : L (row x) ∈ (span ℂ (range row)).map L :=
        ⟨row x, subset_span (mem_range_self x), rfl⟩
      simpa [hvanish] using hx
    have hcoeff (v : Fin n → ℂ) : L v = ∑ j, c j * v j := by
      conv_lhs => rw [← b.sum_repr v]
      simp [b, c, smul_eq_mul, mul_comm]
    have hrel : ∑ j, c j • f j = 0 := by
      ext x
      simpa [row, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
        (hcoeff (row x)).symm.trans (hrow x)
    have hc := Fintype.linearIndependent_iff.mp hf c hrel
    apply hL
    ext v
    simp [hcoeff, hc]
  have hrank : (n : Cardinal) ≤ Module.rank ℂ (span ℂ (range row)) := by
    rw [hspan, rank_top, ← Module.finrank_eq_rank]
    simp
  obtain ⟨x, hx⟩ := exists_independent_selection row n hrank
  refine ⟨x, ?_⟩
  apply IsUnit.ne_zero
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  exact Matrix.linearIndependent_row_iff_isUnit.mp hx

theorem rank_span_le_of_finite_evaluations {I X : Type*} (f : I → X → ℂ) (r : ℕ)
    (h : ∀ (m n : ℕ) (a : Fin m → I) (x : Fin n → X),
      (Matrix.of (fun i j ↦ f (a i) (x j))).rank ≤ r) :
    Module.rank ℂ (span ℂ (range f)) ≤ (r : Cardinal) := by
  by_contra! hr
  have hr' : ((r + 1 : ℕ) : Cardinal) ≤ Module.rank ℂ (span ℂ (range f)) :=
    by simpa using Cardinal.natCast_add_one_le_iff.mpr hr
  obtain ⟨a, ha⟩ := exists_independent_selection f (r + 1) hr'
  obtain ⟨x, hx⟩ := exists_invertible_evaluation (f ∘ a) ha
  let A : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ := Matrix.of (fun i j ↦ f (a i) (x j))
  have hfull : Aᵀ.rank = r + 1 := by
    simpa using Matrix.rank_of_det_ne_zero (A := Aᵀ) hx
  have hbound : A.rank ≤ r := h (r + 1) (r + 1) a x
  rw [Matrix.rank_transpose] at hfull
  rw [hfull] at hbound
  exact Nat.not_succ_le_self r hbound

theorem exists_rank_minor {I J : Type*} [Fintype I] [Fintype J] (A : Matrix I J ℂ) :
    ∃ (i : Fin A.rank ↪ I) (j : Fin A.rank ↪ J), (A.submatrix i j).det ≠ 0 := by
  have hrank : (A.rank : Cardinal) ≤ Module.rank ℂ (span ℂ (range A.col)) := by
    rw [Matrix.rank_eq_finrank_span_cols, Module.finrank_eq_rank]
  obtain ⟨j, hj⟩ := exists_independent_selection A.col A.rank hrank
  obtain ⟨i, hi⟩ := exists_invertible_evaluation (A.col ∘ j) hj
  exact ⟨i, j, hi⟩

end ArithmeticShiftLaws
