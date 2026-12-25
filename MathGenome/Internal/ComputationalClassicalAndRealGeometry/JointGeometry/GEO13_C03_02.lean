import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Cones
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_C03_02
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace JointGeometry.GEO13

open MvPolynomial
open scoped BigOperators

abbrev HasArchimedeanProperty := @Specs.JointGeometry.GEO13.HasArchimedeanProperty

variable {n : ℕ} {M : Set (MvPolynomial (Fin n) ℝ)}

private theorem square_mem (hM : IsQuadraticModule M) (p : MvPolynomial (Fin n) ℝ) :
    p ^ 2 ∈ M := by
  simpa only [mul_one] using hM.2.2 p hM.1

private theorem const_mul_mem (hM : IsQuadraticModule M) {r : ℝ} (hr : 0 ≤ r)
    {a : MvPolynomial (Fin n) ℝ} (ha : a ∈ M) : C r * a ∈ M := by
  simpa only [← map_pow, Real.sq_sqrt hr] using hM.2.2 (C (Real.sqrt r)) ha

private theorem sum_coord_squares_mem (hM : IsQuadraticModule M) (s : Finset (Fin n)) :
    (∑ j ∈ s, (X j : MvPolynomial (Fin n) ℝ) ^ 2) ∈ M := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using square_mem hM 0
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact hM.2.1 (square_mem hM (X j)) ih

private def SquareBounded (M : Set (MvPolynomial (Fin n) ℝ))
    (a : MvPolynomial (Fin n) ℝ) : Prop :=
  ∃ B : ℝ, 0 < B ∧ C B - a ^ 2 ∈ M

private theorem squareBounded_const (hM : IsQuadraticModule M) (c : ℝ) :
    SquareBounded M (C c) := by
  refine ⟨c ^ 2 + 1, by positivity, ?_⟩
  simpa only [map_add, map_pow, map_one, add_sub_cancel_left] using hM.1

private def squareBoundedSubring (hM : IsQuadraticModule M) :
    Subring (MvPolynomial (Fin n) ℝ) where
  carrier := {a | SquareBounded M a}
  zero_mem' := by simpa only [Set.mem_ofPred_eq, map_zero] using squareBounded_const hM 0
  one_mem' := by simpa only [Set.mem_ofPred_eq, map_one] using squareBounded_const hM 1
  neg_mem' := by
    rintro a ⟨B, hB, ha⟩
    exact ⟨B, hB, by simpa only [neg_sq] using ha⟩
  add_mem' := by
    rintro a b ⟨A, hA, ha⟩ ⟨B, hB, hb⟩
    refine ⟨2 * A + 2 * B, by positivity, ?_⟩
    have h : 2 * (C A - a ^ 2) + 2 * (C B - b ^ 2) + (a - b) ^ 2 ∈ M := by
      have ha₂ := hM.2.1 ha ha
      have hb₂ := hM.2.1 hb hb
      rw [← two_mul] at ha₂ hb₂
      exact hM.2.1 (hM.2.1 ha₂ hb₂) (square_mem hM (a - b))
    convert h using 1
    simp only [map_add, map_mul, map_ofNat]
    ring
  mul_mem' := by
    rintro a b ⟨A, hA, ha⟩ ⟨B, hB, hb⟩
    refine ⟨A * B, mul_pos hA hB, ?_⟩
    have h := hM.2.1 (const_mul_mem hM hB.le ha) (hM.2.2 a hb)
    convert h using 1
    simp only [map_mul]
    ring

private theorem squareBound_of_ball (hM : IsQuadraticModule M) {B : ℝ}
    (hB : 0 < B) (hball : C B - (∑ j : Fin n, X j ^ 2) ∈ M)
    (a : MvPolynomial (Fin n) ℝ) : SquareBounded M a := by
  classical
  let S := squareBoundedSubring hM
  have hX (j : Fin n) : X j ∈ S := by
    refine ⟨B, hB, ?_⟩
    have hrest := sum_coord_squares_mem hM (Finset.univ.erase j)
    have h := hM.2.1 hball hrest
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)] at h
    convert h using 1
    ring
  show a ∈ S
  exact MvPolynomial.induction_on a (squareBounded_const hM)
    (fun _ _ hp hq => S.add_mem hp hq) (fun _ j hp => S.mul_mem hp (hX j))

private theorem orderUnit_of_squareBound (hM : IsQuadraticModule M)
    {a : MvPolynomial (Fin n) ℝ} (ha : SquareBounded M a) :
    ∃ N : ℝ, 0 < N ∧ C N + a ∈ M ∧ C N - a ∈ M := by
  obtain ⟨B, hB, hb⟩ := ha
  refine ⟨(B + 1) / 2, by positivity, ?_⟩
  have hhalf : 0 ≤ (1 / 2 : ℝ) := by norm_num
  have htwo : C (1 / 2 : ℝ) * 2 = (1 : MvPolynomial (Fin n) ℝ) := by
    calc
      C (1 / 2 : ℝ) * 2 = C ((1 / 2 : ℝ) * 2) := by rw [map_mul, map_ofNat]
      _ = 1 := by norm_num
  have hconst : C ((B + 1) / 2) =
      (C (1 / 2 : ℝ) : MvPolynomial (Fin n) ℝ) * (C B + 1) := by
    rw [← map_one C, ← map_add, ← map_mul]
    congr 1
    ring
  constructor
  · have h := const_mul_mem hM hhalf (hM.2.1 hb (square_mem hM (a + 1)))
    convert h using 1
    rw [hconst]
    conv_lhs =>
      enter [2]
      rw [← one_mul a, ← htwo]
    ring
  · have h := const_mul_mem hM hhalf (hM.2.1 hb (square_mem hM (a - 1)))
    convert h using 1
    rw [hconst]
    conv_lhs =>
      enter [2]
      rw [← one_mul a, ← htwo]
    ring

/-- The ball condition characterizes the Archimedean property of a quadratic module. -/
theorem archimedean_iff_ball (M : Set (MvPolynomial (Fin n) ℝ))
    (hM : IsQuadraticModule M) :
    HasArchimedeanProperty M ↔ ∃ B : ℝ, 0 < B ∧ C B - (∑ j : Fin n, X j ^ 2) ∈ M := by
  constructor
  · intro h
    obtain ⟨B, hB, _, hball⟩ := h (∑ j : Fin n, X j ^ 2)
    exact ⟨B, hB, hball⟩
  · rintro ⟨B, hB, hball⟩ a
    exact orderUnit_of_squareBound hM (squareBound_of_ball hM hB hball a)

/-- Every polynomial square can be subtracted from some positive constant in the module. -/
theorem squareBound_of_archimedean (M : Set (MvPolynomial (Fin n) ℝ))
    (hM : IsQuadraticModule M) (h : HasArchimedeanProperty M) (a : MvPolynomial (Fin n) ℝ) :
    ∃ B : ℝ, 0 < B ∧ C B - a ^ 2 ∈ M := by
  obtain ⟨B, hB, hball⟩ := (archimedean_iff_ball M hM).mp h
  exact squareBound_of_ball hM hB hball a

end JointGeometry.GEO13
