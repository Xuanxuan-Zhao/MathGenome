import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_PlaneOrder
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_ProjectiveRichness
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Matrix.Mul
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

namespace JointGeometry.ProjectivePlane

universe u v

variable (P : ProjectivePlane.{u, v})

/-- A finite projective plane has a common line size of at least three. -/
theorem exists_order [Finite P.Point] [Finite P.Line] :
    ∃ q : ℕ, 2 ≤ q ∧ P.HasOrder q := by
  classical
  obtain ⟨a, b, c, d, h, _⟩ := P.exists_quadrangle
  let l := P.join h.1
  obtain ⟨x, y, z, hxy, hxz, hyz, hx, hy, hz⟩ := P.exists_three_points_on_line l
  let f : Fin 3 → {p : P.Point // P.Incident p l} := fun i =>
    if i = 0 then ⟨x, hx⟩ else if i = 1 then ⟨y, hy⟩ else ⟨z, hz⟩
  have hf : Function.Injective f := by
    intro i j hij
    have hval := congrArg Subtype.val hij
    fin_cases i <;> fin_cases j <;> simp_all [f]
  let n := Nat.card {p : P.Point // P.Incident p l}
  have hn : 3 ≤ n := by
    simpa [n] using Nat.card_le_card_of_injective f hf
  refine ⟨n - 1, by omega, ?_⟩
  intro m
  obtain ⟨_, _, _, e, _⟩ := P.exists_perspectivity m l
  exact (Nat.card_congr e).trans (show n = n - 1 + 1 by omega)

/-- The pencil through each point has the same size as a line avoiding the point. -/
theorem card_pencil [Finite P.Point] [Finite P.Line] (q : ℕ) (h : P.HasOrder q)
    (p : P.Point) : Nat.card {l : P.Line // P.Incident p l} = q + 1 := by
  obtain ⟨l, hl⟩ := P.exists_line_avoiding_point p
  obtain ⟨e, _⟩ := P.exists_pencilEquiv p l hl
  exact (Nat.card_congr e).trans (h l)

private theorem card_subtype_complement {α : Type*} [Finite α] (r : α → Prop) :
    Nat.card {x // r x} + Nat.card {x // ¬ r x} = Nat.card α := by
  classical
  rw [← Nat.card_sum]
  exact Nat.card_congr (Equiv.sumCompl r)

private theorem card_line_without_point [Finite P.Point] (q : ℕ) (h : P.HasOrder q)
    (p : P.Point) (l : P.Line) (hp : P.Incident p l) :
    Nat.card {x : P.Point // P.Incident x l ∧ x ≠ p} = q := by
  let r : {x : P.Point // P.Incident x l} → Prop := fun x => x.val = p
  have : Subsingleton {x // r x} :=
    ⟨fun x y => Subtype.ext (Subtype.ext (x.property.trans y.property.symm))⟩
  have hsingle : Nat.card {x // r x} = 1 := Nat.card_of_subsingleton ⟨⟨p, hp⟩, rfl⟩
  have hsplit := card_subtype_complement r
  rw [hsingle, h l] at hsplit
  let e : {x // ¬ r x} ≃ {x : P.Point // P.Incident x l ∧ x ≠ p} :=
    ⟨fun x => ⟨x.val.val, x.val.property, x.property⟩,
      fun x => ⟨⟨x.val, x.property.1⟩, x.property.2⟩,
      fun _ => rfl, fun _ => rfl⟩
  rw [← Nat.card_congr e]
  omega

/-- Each point different from the center belongs to its unique join with the center. -/
private noncomputable def pointsOffCenterEquiv (p : P.Point) :
    (Σ l : {l : P.Line // P.Incident p l},
      {x : P.Point // P.Incident x l.val ∧ x ≠ p}) ≃ {x : P.Point // x ≠ p} := by
  let joinProperty (x : {x : P.Point // x ≠ p}) :=
    P.toIncidenceStructure.join_eq_iff P.unique_join x.property
  refine
    { toFun := fun x => ⟨x.2.val, x.2.property.2⟩
      invFun := fun x =>
        let hj := (joinProperty x (P.join x.property)).mp rfl
        ⟨⟨P.join x.property, hj.2⟩, ⟨x.val, hj.1, x.property⟩⟩
      left_inv := ?_
      right_inv := fun _ => rfl }
  rintro ⟨⟨l, hl⟩, x, hx, hxp⟩
  have he : l = P.join hxp :=
    (joinProperty ⟨x, hxp⟩ l).mpr ⟨hx, hl⟩
  cases he
  rfl

/-- Counting via a pencil gives the points, and counting incident flags gives the lines. -/
theorem card_points_and_lines [Finite P.Point] [Finite P.Line] (q : ℕ) (h : P.HasOrder q) :
    Nat.card P.Point = q ^ 2 + q + 1 ∧ Nat.card P.Line = q ^ 2 + q + 1 := by
  classical
  obtain ⟨p, _, _, _, _⟩ := P.exists_quadrangle
  let : Fintype {l : P.Line // P.Incident p l} := Fintype.ofFinite _
  have hoff := (Nat.card_congr (P.pointsOffCenterEquiv p)).symm
  rw [Nat.card_sigma] at hoff
  simp_rw [P.card_line_without_point q h p _ (Subtype.property _)] at hoff
  rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
    P.card_pencil q h p, nsmul_eq_mul] at hoff
  have hs := card_subtype_complement (fun x : P.Point => x = p)
  have : Subsingleton {x : P.Point // x = p} :=
    ⟨fun x y => Subtype.ext (x.property.trans y.property.symm)⟩
  rw [Nat.card_of_subsingleton (⟨p, rfl⟩ : {x : P.Point // x = p}), hoff] at hs
  have hp : Nat.card P.Point = q ^ 2 + q + 1 := by
    rw [← hs, Nat.cast_id]
    ring
  let : Fintype P.Point := Fintype.ofFinite _
  let : Fintype P.Line := Fintype.ofFinite _
  let swapFlags : (Σ x : P.Point, {l : P.Line // P.Incident x l}) ≃
      (Σ l : P.Line, {x : P.Point // P.Incident x l}) :=
    ⟨fun x => ⟨x.2.val, x.1, x.2.property⟩,
      fun x => ⟨x.2.val, x.1, x.2.property⟩, fun _ => rfl, fun _ => rfl⟩
  have hflags := Nat.card_congr swapFlags
  rw [Nat.card_sigma, Nat.card_sigma] at hflags
  have hline (l : P.Line) : Nat.card {x : P.Point // P.Incident x l} = q + 1 := h l
  simp_rw [P.card_pencil q h, hline, Finset.sum_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card, nsmul_eq_mul, Nat.cast_id] at hflags
  exact ⟨hp, (Nat.eq_of_mul_eq_mul_right (Nat.succ_pos q) hflags).symm.trans hp⟩

private theorem card_common_points [Fintype P.Point] {l m : P.Line} (hlm : l ≠ m) :
    Nat.card {x : P.Point // P.Incident x l ∧ P.Incident x m} = 1 := by
  have : Subsingleton {x : P.Point // P.Incident x l ∧ P.Incident x m} :=
    ⟨fun x y => Subtype.ext (((P.meet_eq_iff hlm _).mpr x.property).trans
      ((P.meet_eq_iff hlm _).mpr y.property).symm)⟩
  exact Nat.card_of_subsingleton ⟨P.meet hlm, (P.meet_eq_iff hlm _).mp rfl⟩

open Classical in
private theorem incidenceGram [Fintype P.Point] [DecidableEq P.Line] (R : Type*)
    [Semiring R] (A : Matrix P.Line P.Point R)
    (hA : ∀ l p, A l p = if P.Incident p l then 1 else 0)
    (q : ℕ) (h : P.HasOrder q) :
    A * A.transpose = (q : R) • (1 : Matrix P.Line P.Line R) + Matrix.of (fun _ _ => 1) := by
  ext l m
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply, Matrix.of_apply, smul_eq_mul]
  have sum_indicator (r : P.Point → Prop) [DecidablePred r] :
      (∑ p, if r p then (1 : R) else 0) = (Nat.card {p // r p} : R) := by
    rw [Finset.sum_boole, Nat.card_eq_fintype_card]
    congr 1
    exact (Fintype.card_of_subtype _ (by simp)).symm
  by_cases hlm : l = m
  · subst m
    simp only [hA, ite_true, mul_one]
    simp_rw [show ∀ p, ((if P.Incident p l then 1 else 0 : R) *
        (if P.Incident p l then 1 else 0)) = (if P.Incident p l then 1 else 0) by
      intro p
      split <;> simp]
    rw [sum_indicator, h l, Nat.cast_add, Nat.cast_one]
  · simp only [hA, ite_eq_right hlm, mul_zero, zero_add]
    simp_rw [show ∀ p, ((if P.Incident p l then 1 else 0 : R) *
        (if P.Incident p m then 1 else 0)) =
        (if P.Incident p l ∧ P.Incident p m then 1 else 0) by
      intro p
      by_cases hpl : P.Incident p l <;> by_cases hpm : P.Incident p m <;> simp [hpl, hpm]]
    rw [sum_indicator (fun p => P.Incident p l ∧ P.Incident p m),
      P.card_common_points hlm, Nat.cast_one]

/-- The row Gram matrix of the integral incidence matrix is `qI + J`. -/
theorem incidenceMatrix_mul_transpose [Fintype P.Point] [DecidableEq P.Line]
    (q : ℕ) (h : P.HasOrder q) :
    P.incidenceMatrix * P.incidenceMatrix.transpose =
      (q : ℤ) • (1 : Matrix P.Line P.Line ℤ) + Matrix.of (fun _ _ => 1) :=
  P.incidenceGram ℤ _ P.incidenceMatrix_apply q h

/-- The same Gram identity over the rationals. -/
theorem rationalIncidenceMatrix_mul_transpose [Fintype P.Point] [DecidableEq P.Line]
    (q : ℕ) (h : P.HasOrder q) :
    P.rationalIncidenceMatrix * P.rationalIncidenceMatrix.transpose =
      (q : ℚ) • (1 : Matrix P.Line P.Line ℚ) + Matrix.of (fun _ _ => 1) := by
  apply P.incidenceGram ℚ _ _ q h
  classical
  intro l p
  by_cases hp : P.Incident p l <;> simp [hp]

end JointGeometry.ProjectivePlane
