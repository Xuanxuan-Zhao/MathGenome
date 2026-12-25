import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_MatrixForms
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C05_08_Smith
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Matrix.Permutation

/-! Certified integer Smith reduction by Euclidean elimination. -/

namespace JointGeometry.SmithReduction

open Matrix MatrixForms
open Specs.JointGeometry.SmithReduction (Result Correct)

private abbrev Mat (m n : ℕ) := Matrix (Fin m) (Fin n) ℤ

private structure Table (m n : ℕ) where
  entries : Vector (Vector ℤ n) m

/-- Evaluate each entry once before using a matrix in subsequent elimination steps. -/
@[noinline] private def makeTable {m n : ℕ} (A : Mat m n) : Table m n :=
  ⟨Vector.ofFn (fun i => Vector.ofFn (A i))⟩

private def Table.toMatrix {m n : ℕ} (T : Table m n) : Mat m n :=
  Matrix.of (fun i j => (T.entries.get i).get j)

private abbrev tabulate {m n : ℕ} (A : Mat m n) : Mat m n :=
  (makeTable A).toMatrix

@[simp] private theorem tabulate_eq {m n : ℕ} (A : Mat m n) : tabulate A = A := by
  ext i j
  simp [tabulate, makeTable, Table.toMatrix, Vector.get, Fin.cast]

private theorem unimodular_one (n : ℕ) : IsUnimodular (1 : Mat n n) :=
  ⟨1, one_mul _, one_mul _⟩

private theorem unimodular_mul {n : ℕ} {U V : Mat n n}
    (hU : IsUnimodular U) (hV : IsUnimodular V) : IsUnimodular (U * V) := by
  obtain ⟨U', hU₁, hU₂⟩ := hU
  obtain ⟨V', hV₁, hV₂⟩ := hV
  exact ⟨V' * U', by rw [Matrix.mul_assoc U V, ← Matrix.mul_assoc V V', hV₁, one_mul, hU₁],
    by rw [Matrix.mul_assoc V' U', ← Matrix.mul_assoc U' U, hU₂, one_mul, hV₂]⟩

private structure Step {m n : ℕ} (A : Mat m n) where
  table : Table m n
  left : Mat m m
  right : Mat n n
  eq_mul : table.toMatrix = left * A * right
  left_ok : IsUnimodular left
  right_ok : IsUnimodular right

private abbrev Step.output {m n : ℕ} {A : Mat m n} (s : Step A) : Mat m n :=
  s.table.toMatrix

private def Step.id {m n : ℕ} (A : Mat m n) : Step A :=
  ⟨makeTable A, 1, 1, by simp [tabulate_eq], unimodular_one m, unimodular_one n⟩

private def Step.ofLeft {m n : ℕ} (A : Mat m n) (L : Mat m m)
    (h : IsUnimodular L) : Step A :=
  ⟨makeTable (L * A), L, 1, by change tabulate _ = _; simp, h, unimodular_one n⟩

private def Step.then {m n : ℕ} {A : Mat m n} (s : Step A) (t : Step s.output) : Step A :=
  ⟨t.table, t.left * s.left, s.right * t.right,
    by
      calc
        t.output = t.left * s.output * t.right := t.eq_mul
        _ = t.left * (s.left * A * s.right) * t.right :=
          congrArg (fun M => t.left * M * t.right) s.eq_mul
        _ = _ := by simp only [Matrix.mul_assoc],
    unimodular_mul t.left_ok s.left_ok, unimodular_mul s.right_ok t.right_ok⟩

private theorem unimodular_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    IsUnimodular (σ.permMatrix ℤ) :=
  ⟨σ⁻¹.permMatrix ℤ, by rw [← permMatrix_mul]; simp, by rw [← permMatrix_mul]; simp⟩

private def swapRows {m n : ℕ} (A : Mat m n) (i j : Fin m) : Step A :=
  let σ := Equiv.swap i j
  ⟨makeTable (A.submatrix σ id), σ.permMatrix ℤ, 1, by
    change tabulate _ = _
    rw [tabulate_eq, Matrix.mul_one]
    ext k l
    exact (congrFun (permMatrix_mulVec σ (v := fun r => A r l)) k).symm,
    unimodular_perm σ, unimodular_one n⟩

private def swapCols {m n : ℕ} (A : Mat m n) (i j : Fin n) : Step A :=
  let σ := Equiv.swap i j
  ⟨makeTable (A.submatrix id σ), 1, σ.permMatrix ℤ, by
    change tabulate _ = _
    rw [tabulate_eq, Matrix.one_mul]
    ext k l
    exact (congrFun (vecMul_permMatrix σ (v := A k)) l).symm,
    unimodular_one m, unimodular_perm σ⟩

@[simp] private theorem swapRows_apply {m n : ℕ} (A : Mat m n) (i j k : Fin m) (l : Fin n) :
    (swapRows A i j).output k l = A (Equiv.swap i j k) l := by
  change tabulate (A.submatrix (Equiv.swap i j) id) k l = _
  rw [tabulate_eq]
  rfl

@[simp] private theorem swapCols_apply {m n : ℕ} (A : Mat m n) (i j l : Fin n) (k : Fin m) :
    (swapCols A i j).output k l = A k (Equiv.swap i j l) := by
  change tabulate (A.submatrix id (Equiv.swap i j)) k l = _
  rw [tabulate_eq]
  rfl

private theorem unimodular_transvection {n : ℕ} {i j : Fin n} (h : i ≠ j) (c : ℤ) :
    IsUnimodular (transvection i j c) :=
  ⟨transvection i j (-c), by rw [transvection_mul_transvection_same i j h]; simp,
    by rw [transvection_mul_transvection_same i j h]; simp⟩

private theorem unimodular_shear {n : ℕ} (N : Mat n n) (h : N * N = 0) :
    IsUnimodular (1 + N) :=
  ⟨1 - N, by simp only [Matrix.add_mul, Matrix.mul_sub, one_mul, mul_one, h, add_zero, add_sub_cancel_right],
    by simp [Matrix.sub_mul, Matrix.mul_add, h]⟩

private def first {n : ℕ} : Fin (n + 1) → ℤ := Pi.single 0 1

private theorem first_dot {n : ℕ} (v : Fin (n + 1) → ℤ) : first ⬝ᵥ v = v 0 := by
  simp [first, single_dotProduct]

private theorem dot_first {n : ℕ} (v : Fin (n + 1) → ℤ) : v ⬝ᵥ first = v 0 := by
  simp [first, dotProduct_single]

/-- Add a multiple of row zero to each other row. -/
private def shearRows {m n : ℕ} (A : Mat (m + 1) n) (v : Fin (m + 1) → ℤ)
    (h : v 0 = 0) : Step A :=
  ⟨makeTable (Matrix.of fun i j => A i j + v i * A 0 j), 1 + vecMulVec v first, 1,
    by
      change tabulate _ = _
      rw [tabulate_eq, Matrix.mul_one]
      ext i j
      simp [Matrix.add_mul, vecMulVec_mul, vecMul, first_dot, vecMulVec_apply],
    unimodular_shear _ (by
      rw [vecMulVec_mul_vecMulVec, first_dot, h]
      ext i j
      simp), unimodular_one n⟩

/-- Add a multiple of column zero to each other column. -/
private def shearCols {m n : ℕ} (A : Mat m (n + 1)) (v : Fin (n + 1) → ℤ)
    (h : v 0 = 0) : Step A :=
  ⟨makeTable (Matrix.of fun i j => A i j + A i 0 * v j), 1, 1 + vecMulVec first v,
    by
      change tabulate _ = _
      rw [tabulate_eq, Matrix.one_mul]
      ext i j
      simp [Matrix.mul_add, mul_vecMulVec, Matrix.mulVec, dot_first, vecMulVec_apply],
    unimodular_one m, unimodular_shear _ (by
      rw [vecMulVec_mul_vecMulVec, dot_first, h]
      ext i j
      simp)⟩

@[simp] private theorem shearRows_apply {m n : ℕ} (A : Mat (m + 1) n)
    (v : Fin (m + 1) → ℤ) (h : v 0 = 0) (i : Fin (m + 1)) (j : Fin n) :
    (shearRows A v h).output i j = A i j + v i * A 0 j := by
  change tabulate (Matrix.of fun i j => A i j + v i * A 0 j) i j = _
  rw [tabulate_eq]
  rfl

@[simp] private theorem shearCols_apply {m n : ℕ} (A : Mat m (n + 1))
    (v : Fin (n + 1) → ℤ) (h : v 0 = 0) (i : Fin m) (j : Fin (n + 1)) :
    (shearCols A v h).output i j = A i j + A i 0 * v j := by
  change tabulate (Matrix.of fun i j => A i j + A i 0 * v j) i j = _
  rw [tabulate_eq]
  rfl

private abbrev pivot {m n : ℕ} (A : Mat (m + 1) (n + 1)) : ℤ := A 0 0

private def divideCol {m n : ℕ} (A : Mat (m + 1) (n + 1)) : Step A :=
  shearRows A (Fin.cons 0 fun i => -(A i.succ 0 / pivot A)) (by simp)

private def divideRow {m n : ℕ} (A : Mat (m + 1) (n + 1)) : Step A :=
  shearCols A (Fin.cons 0 fun j => -(A 0 j.succ / pivot A)) (by simp)

@[simp] private theorem divideCol_first {m n : ℕ} (A : Mat (m + 1) (n + 1)) (j : Fin (n + 1)) :
    (divideCol A).output 0 j = A 0 j := by simp [divideCol]

@[simp] private theorem divideRow_first {m n : ℕ} (A : Mat (m + 1) (n + 1)) (i : Fin (m + 1)) :
    (divideRow A).output i 0 = A i 0 := by simp [divideRow]

@[simp] private theorem divideCol_remainder {m n : ℕ} (A : Mat (m + 1) (n + 1)) (i : Fin m) :
    (divideCol A).output i.succ 0 = A i.succ 0 % pivot A := by
  simp [divideCol, Int.emod_def, sub_eq_add_neg, mul_comm]

@[simp] private theorem divideRow_remainder {m n : ℕ} (A : Mat (m + 1) (n + 1)) (j : Fin n) :
    (divideRow A).output 0 j.succ = A 0 j.succ % pivot A := by
  simp [divideRow, Int.emod_def, sub_eq_add_neg]

private structure Smaller {m n : ℕ} (A : Mat (m + 1) (n + 1)) where
  step : Step A
  positive : 0 < pivot step.output
  decreases : (pivot step.output).natAbs < (pivot A).natAbs

private def Smaller.prepend {m n : ℕ} {A : Mat (m + 1) (n + 1)} (s : Step A)
    (t : Smaller s.output) (h : pivot s.output = pivot A) : Smaller A :=
  ⟨s.then t.step, t.positive, by change (pivot t.step.output).natAbs < _; rw [← h]; exact t.decreases⟩

private structure Isolated {m n : ℕ} (A : Mat (m + 1) (n + 1)) where
  step : Step A
  positive : 0 < pivot step.output
  col_zero : ∀ i : Fin m, step.output i.succ 0 = 0
  row_zero : ∀ j : Fin n, step.output 0 j.succ = 0
  divides : ∀ (i : Fin m) (j : Fin n), pivot step.output ∣ step.output i.succ j.succ

private def Isolated.prepend {m n : ℕ} {A : Mat (m + 1) (n + 1)} (s : Step A)
    (t : Isolated s.output) : Isolated A :=
  ⟨s.then t.step, t.positive, t.col_zero, t.row_zero, t.divides⟩

private theorem remainder_bounds {p b : ℤ} (hp : 0 < p) (hb : ¬ p ∣ b) :
    0 < b % p ∧ (b % p).natAbs < p.natAbs := by
  have h₀ := Int.emod_nonneg b (ne_of_gt hp)
  have h₁ := Int.emod_lt_of_pos b hp
  have h₂ : b % p ≠ 0 := mt Int.dvd_of_emod_eq_zero hb
  exact ⟨by omega, by omega⟩

private def smallerByRow {m n : ℕ} (A : Mat (m + 1) (n + 1)) (hp : 0 < pivot A)
    (i : Fin m) (hi : ¬ pivot A ∣ A i.succ 0) : Smaller A := by
  let s := divideCol A
  let t := swapRows s.output 0 i.succ
  have h : pivot t.output = A i.succ 0 % pivot A := by
    change (swapRows (divideCol A).output 0 i.succ).output 0 0 = _
    simp
  have h₁ := (remainder_bounds hp hi).1
  have h₂ := (remainder_bounds hp hi).2
  exact ⟨s.then t, by change 0 < pivot t.output; rw [h]; exact h₁,
    by change (pivot t.output).natAbs < _; rw [h]; exact h₂⟩

private def smallerByCol {m n : ℕ} (A : Mat (m + 1) (n + 1)) (hp : 0 < pivot A)
    (j : Fin n) (hj : ¬ pivot A ∣ A 0 j.succ) : Smaller A := by
  let s := divideRow A
  let t := swapCols s.output 0 j.succ
  have h : pivot t.output = A 0 j.succ % pivot A := by
    change (swapCols (divideRow A).output 0 j.succ).output 0 0 = _
    simp
  have h₁ := (remainder_bounds hp hj).1
  have h₂ := (remainder_bounds hp hj).2
  exact ⟨s.then t, by change 0 < pivot t.output; rw [h]; exact h₁,
    by change (pivot t.output).natAbs < _; rw [h]; exact h₂⟩

private def addRowToFirst {m n : ℕ} (A : Mat (m + 1) n) (i : Fin m) : Step A :=
  Step.ofLeft A (transvection 0 i.succ 1) (unimodular_transvection (Fin.succ_ne_zero i).symm 1)

@[simp] private theorem addRowToFirst_apply {m n : ℕ} (A : Mat (m + 1) n) (i : Fin m) (j : Fin n) :
    (addRowToFirst A i).output 0 j = A 0 j + A i.succ j := by
  change tabulate (transvection 0 i.succ (1 : ℤ) * A) 0 j = _
  rw [tabulate_eq]
  simp

private def pivotPass {m n : ℕ} (A : Mat (m + 1) (n + 1)) (hp : 0 < pivot A) :
    Smaller A ⊕ Isolated A := by
  if hc : ∃ i : Fin m, ¬ pivot A ∣ A i.succ 0 then
    exact .inl (smallerByRow A hp (Fin.find _ hc) (Fin.find_spec hc))
  else
    let s := divideCol A
    have hs : pivot s.output = pivot A := divideCol_first A 0
    have hz : ∀ i : Fin m, s.output i.succ 0 = 0 := fun i =>
      (divideCol_remainder A i).trans (Int.emod_eq_zero_of_dvd (not_not.mp (not_exists.mp hc i)))
    if hr : ∃ j : Fin n, ¬ pivot s.output ∣ s.output 0 j.succ then
      exact .inl ((smallerByCol s.output (hs.symm ▸ hp) (Fin.find _ hr) (Fin.find_spec hr)).prepend s hs)
    else
      let t := divideRow s.output
      have ht : pivot t.output = pivot s.output := divideRow_first s.output 0
      have htc : ∀ i : Fin m, t.output i.succ 0 = 0 := fun i =>
        (divideRow_first s.output i.succ).trans (hz i)
      have htr : ∀ j : Fin n, t.output 0 j.succ = 0 := fun j =>
        (divideRow_remainder s.output j).trans (Int.emod_eq_zero_of_dvd (not_not.mp (not_exists.mp hr j)))
      if hb : ∃ (i : Fin m) (j : Fin n), ¬ pivot t.output ∣ t.output i.succ j.succ then
        let i := Fin.find _ hb
        have hi : ∃ j : Fin n, ¬ pivot t.output ∣ t.output i.succ j.succ := Fin.find_spec hb
        let j := Fin.find _ hi
        have hj : ¬ pivot t.output ∣ t.output i.succ j.succ := Fin.find_spec hi
        let u := addRowToFirst t.output i
        have hu : pivot u.output = pivot t.output := by
          change (addRowToFirst t.output i).output 0 0 = _
          rw [addRowToFirst_apply, htc, add_zero]
        have huv : u.output 0 j.succ = t.output i.succ j.succ := by
          change (addRowToFirst t.output i).output 0 j.succ = _
          rw [addRowToFirst_apply, htr, zero_add]
        have hpu : 0 < pivot u.output := by rw [hu, ht, hs]; exact hp
        have hbad : ¬ pivot u.output ∣ u.output 0 j.succ := by rwa [hu, huv]
        exact .inl ((((smallerByCol u.output hpu j hbad).prepend u hu).prepend t ht).prepend s hs)
      else
        exact .inr ⟨s.then t, by change 0 < pivot t.output; rwa [ht, hs], htc, htr,
          fun i j => not_not.mp (not_exists.mp (not_exists.mp hb i) j)⟩

private def isolateWithin {m n : ℕ} : (fuel : ℕ) → (A : Mat (m + 1) (n + 1)) →
    0 < pivot A → (pivot A).natAbs < fuel → Isolated A
  | 0, _, _, h => (Nat.not_lt_zero _ h).elim
  | fuel + 1, A, hp, h =>
    match pivotPass A hp with
    | .inl s =>
      have hnext : (pivot s.step.output).natAbs < fuel := by
        have := s.decreases
        omega
      (isolateWithin fuel s.step.output s.positive hnext).prepend s.step
    | .inr s => s

private def isolate {m n : ℕ} (A : Mat (m + 1) (n + 1)) (hp : 0 < pivot A) :
    Isolated A :=
  isolateWithin ((pivot A).natAbs + 1) A hp (Nat.lt_succ_self _)

private def start {m n : ℕ} (A : Mat (m + 1) (n + 1)) (i : Fin (m + 1)) (j : Fin (n + 1))
    (h : A i j ≠ 0) : {s : Step A // 0 < pivot s.output} := by
  let s := swapRows A 0 i
  let t := swapCols s.output 0 j
  have he : pivot t.output = A i j := by
    change (swapCols (swapRows A 0 i).output 0 j).output 0 0 = _
    simp
  if hs : 0 < pivot t.output then
    exact ⟨s.then t, hs⟩
  else
    let u := Step.ofLeft t.output (-1) (show IsUnimodular (-1 : Mat (m + 1) (m + 1)) from
      ⟨-1, by simp, by simp⟩)
    refine ⟨(s.then t).then u, ?_⟩
    change 0 < tabulate ((-1 : Mat (m + 1) (m + 1)) * t.output) 0 0
    rw [tabulate_eq, Matrix.neg_mul, Matrix.one_mul, Matrix.neg_apply]
    change 0 < -pivot t.output
    omega

private def tail {m n : ℕ} (A : Mat (m + 1) (n + 1)) : Mat m n :=
  A.submatrix Fin.succ Fin.succ

private def border {m n : ℕ} (d : ℤ) (A : Mat m n) : Mat (m + 1) (n + 1) :=
  Matrix.of fun i j =>
    Fin.cases (Fin.cases d (fun _ => 0) j) (fun i => Fin.cases 0 (A i) j) i

@[simp] private theorem border_zero_zero {m n : ℕ} (d : ℤ) (A : Mat m n) :
    border d A 0 0 = d := rfl

@[simp] private theorem border_succ_zero {m n : ℕ} (d : ℤ) (A : Mat m n) (i : Fin m) :
    border d A i.succ 0 = 0 := by simp [border]

@[simp] private theorem border_zero_succ {m n : ℕ} (d : ℤ) (A : Mat m n) (j : Fin n) :
    border d A 0 j.succ = 0 := by simp [border]

@[simp] private theorem border_succ_succ {m n : ℕ} (d : ℤ) (A : Mat m n) (i : Fin m) (j : Fin n) :
    border d A i.succ j.succ = A i j := by simp [border]

private theorem border_mul {m k n : ℕ} (d e : ℤ) (A : Mat m k) (B : Mat k n) :
    border d A * border e B = border (d * e) (A * B) := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ]

private theorem border_one (n : ℕ) :
    border 1 (1 : Mat n n) = 1 := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    simp [Matrix.one_apply, Ne.symm (Fin.succ_ne_zero _)]

private theorem unimodular_border {n : ℕ} {U : Mat n n} (hU : IsUnimodular U) :
    IsUnimodular (border 1 U) := by
  obtain ⟨V, hUV, hVU⟩ := hU
  exact ⟨border 1 V, by rw [border_mul, hUV, one_mul, border_one],
    by rw [border_mul, hVU, one_mul, border_one]⟩

private theorem Isolated.eq_border {m n : ℕ} {A : Mat (m + 1) (n + 1)} (s : Isolated A) :
    s.step.output = border (pivot s.step.output) (tail s.step.output) := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · rfl
  · simpa only [border_zero_succ] using s.row_zero j
  · simpa only [border_succ_zero] using s.col_zero i
  · simp [tail]

private def extendStep {m n : ℕ} (A : Mat (m + 1) (n + 1)) (s : Isolated A)
    (t : Step (tail s.step.output)) : Step s.step.output :=
  ⟨makeTable (border (pivot s.step.output) t.output), border 1 t.left, border 1 t.right,
    by
      change tabulate _ = _
      rw [tabulate_eq]
      conv_rhs => arg 1; arg 2; rw [s.eq_border]
      rw [border_mul, border_mul, one_mul, mul_one]
      exact congrArg (border (pivot s.step.output)) t.eq_mul,
    unimodular_border t.left_ok, unimodular_border t.right_ok⟩

private theorem Step.preservesDvd {m n : ℕ} {A : Mat m n} (s : Step A) {d : ℤ}
    (h : ∀ i j, d ∣ A i j) (i : Fin m) (j : Fin n) : d ∣ s.output i j := by
  change d ∣ (s.table.toMatrix) i j
  rw [s.eq_mul, Matrix.mul_apply]
  apply Finset.dvd_sum
  intro k _
  apply dvd_mul_of_dvd_left
  rw [Matrix.mul_apply]
  exact Finset.dvd_sum fun l _ => dvd_mul_of_dvd_right (h l k) _

private abbrev smithDiag {m n : ℕ} (A : Mat m n) (i : Fin (min m n)) : ℤ :=
  A (Fin.castLE (Nat.min_le_left m n) i) (Fin.castLE (Nat.min_le_right m n) i)

private theorem smith_zero (m n : ℕ) : IsSmithForm (0 : Mat m n) := by
  refine ⟨⟨0, Nat.zero_lt_succ _⟩, ?_, ?_, ?_⟩
  · intro i h
    exact (Nat.not_lt_zero _ h).elim
  · intro i j _ h
    exact (Nat.not_lt_zero _ h).elim
  · intros
    rfl

private theorem smithDiag_border_zero {m n : ℕ} (A : Mat m n) (d : ℤ)
    (i : Fin (min (m + 1) (n + 1))) (hi : i.val = 0) :
    smithDiag (border d A) i = d := by
  have h₁ : Fin.castLE (Nat.min_le_left (m + 1) (n + 1)) i = 0 := Fin.ext hi
  have h₂ : Fin.castLE (Nat.min_le_right (m + 1) (n + 1)) i = 0 := Fin.ext hi
  unfold smithDiag
  rw [h₁, h₂, border_zero_zero]

private theorem smithDiag_border_succ {m n : ℕ} (A : Mat m n) (d : ℤ)
    (i : Fin (min (m + 1) (n + 1))) (k : Fin (min m n)) (hi : i.val = k.val + 1) :
    smithDiag (border d A) i = smithDiag A k := by
  have h₁ : Fin.castLE (Nat.min_le_left (m + 1) (n + 1)) i =
      (Fin.castLE (Nat.min_le_left m n) k).succ := Fin.ext hi
  have h₂ : Fin.castLE (Nat.min_le_right (m + 1) (n + 1)) i =
      (Fin.castLE (Nat.min_le_right m n) k).succ := Fin.ext hi
  unfold smithDiag
  rw [h₁, h₂, border_succ_succ]

private theorem smith_border {m n : ℕ} (A : Mat m n) (d : ℤ)
    (hA : IsSmithForm A) (hd : 0 < d) (hdiv : ∀ i j, d ∣ A i j) :
    IsSmithForm (border d A) := by
  obtain ⟨r, hpos, hchain, hzero⟩ := hA
  have hm : min (m + 1) (n + 1) = min m n + 1 := by omega
  have hr := r.isLt
  refine ⟨⟨r.val + 1, by omega⟩, ?_, ?_, ?_⟩
  · intro i hi
    change i.val < r.val + 1 at hi
    change 0 < smithDiag (border d A) i
    by_cases h₀ : i.val = 0
    · rwa [smithDiag_border_zero A d i h₀]
    · let k : Fin (min m n) := ⟨i.val - 1, by have := i.isLt; omega⟩
      rw [smithDiag_border_succ A d i k (by dsimp [k]; omega)]
      exact hpos k (by dsimp [k]; omega)
  · intro i j hij hj
    change j.val < r.val + 1 at hj
    change smithDiag (border d A) i ∣ smithDiag (border d A) j
    let l : Fin (min m n) := ⟨j.val - 1, by have := j.isLt; omega⟩
    rw [smithDiag_border_succ A d j l (by dsimp [l]; omega)]
    by_cases h₀ : i.val = 0
    · rw [smithDiag_border_zero A d i h₀]
      exact hdiv _ _
    · let k : Fin (min m n) := ⟨i.val - 1, by have := i.isLt; omega⟩
      rw [smithDiag_border_succ A d i k (by dsimp [k]; omega)]
      exact hchain k l (by dsimp [k, l]; omega) (by dsimp [l]; omega)
  · intro i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · intro h
      simp at h
    · intro _
      exact border_zero_succ d A j
    · intro _
      exact border_succ_zero d A i
    · intro h
      rw [border_succ_succ]
      exact hzero i j (by simp only [Fin.val_succ] at h; omega)

private structure Certified {m n : ℕ} (A : Mat m n) where
  step : Step A
  smith : IsSmithForm step.output

private def zeroReduction {m n : ℕ} (A : Mat m n) (h : A = 0) : Certified A :=
  ⟨Step.id A, by change IsSmithForm (tabulate A); rw [tabulate_eq, h]; exact smith_zero m n⟩

private def reduce : (m n : ℕ) → (A : Mat m n) → Certified A
  | 0, _, A => zeroReduction A (Matrix.ext fun i _ => Fin.elim0 i)
  | _ + 1, 0, A => zeroReduction A (Matrix.ext fun _ j => Fin.elim0 j)
  | m + 1, n + 1, A => by
    letI : DecidablePred (fun i : Fin (m + 1) => ∃ j : Fin (n + 1), A i j ≠ 0) :=
      fun i => Nat.decidableExistsFin (fun j : Fin (n + 1) => A i j ≠ 0)
    if h : ∃ (i : Fin (m + 1)) (j : Fin (n + 1)), A i j ≠ 0 then
      let i := Fin.find _ h
      have hi : ∃ j : Fin (n + 1), A i j ≠ 0 := Fin.find_spec h
      let j := Fin.find _ hi
      let s := start A i j (Fin.find_spec hi)
      let t := isolate s.val.output s.property
      let r := reduce m n (tail t.step.output)
      refine ⟨(s.val.then t.step).then (extendStep s.val.output t r.step), ?_⟩
      change IsSmithForm (tabulate (border (pivot t.step.output) r.step.output))
      rw [tabulate_eq]
      exact smith_border r.step.output (pivot t.step.output) r.smith t.positive
        (r.step.preservesDvd t.divides)
    else
      exact zeroReduction A (Matrix.ext fun i j => not_not.mp (not_exists.mp (not_exists.mp h i) j))
termination_by m _ _ => m

/-- Compute Smith form and both unimodular transformations by integer row and column operations. -/
def smithReduction {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) : Result m n :=
  let r := reduce m n A
  ⟨r.step.output, r.step.left, r.step.right⟩

theorem smithReduction_correct {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    Correct A (smithReduction A) :=
  let r := reduce m n A
  ⟨r.smith, r.step.eq_mul, r.step.left_ok, r.step.right_ok⟩

theorem reduction_exists : Specs.JointGeometry.SmithReduction.reductionExists :=
  ⟨@smithReduction, @smithReduction_correct⟩

end JointGeometry.SmithReduction
