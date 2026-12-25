import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_C04_02_Delete
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_PlaneCount
import Batteries.Tactic.OpenPrivate

namespace JointGeometry.ProjectivePlane

open private card_subtype_complement from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_PlaneCount

universe u v

variable (P : ProjectivePlane.{u, v}) [Finite P.Point] [Finite P.Line]

/-- The surviving points are the complement of the (q+1) points on the deleted line. -/
private theorem card_deleteLine_points (q : ℕ) (h : P.HasOrder q) (H : P.Line) :
    Nat.card (P.deleteLine H).Point = q ^ 2 := by
  have hsplit := card_subtype_complement (fun p : P.Point => P.Incident p H)
  rw [h H, (P.card_points_and_lines q h).1] at hsplit
  change Nat.card {p : P.Point // ¬ P.Incident p H} = _
  omega

/-- A parallel class consists of the pencil at its deleted point with the deleted line removed. -/
private theorem card_deletedParallelClass (q : ℕ) (h : P.HasOrder q) (H : P.Line)
    (c : P.DeletedParallelClasses H) :
    Nat.card {l : (P.deleteLine H).Line // Quot.mk (P.deleteLine H).Parallel l = c} = q := by
  let p := P.deletedParallelClassesEquiv H c
  let r : {l : P.Line // P.Incident p.val l} → Prop := fun l => l.val = H
  have : Subsingleton {l // r l} :=
    ⟨fun l m => Subtype.ext (Subtype.ext (l.property.trans m.property.symm))⟩
  have hsingle : Nat.card {l // r l} = 1 :=
    Nat.card_of_subsingleton (⟨⟨H, p.property⟩, rfl⟩ : {l // r l})
  have hsplit := card_subtype_complement r
  rw [hsingle, P.card_pencil q h p.val] at hsplit
  let e : {l : (P.deleteLine H).Line // Quot.mk (P.deleteLine H).Parallel l = c} ≃
      {l // ¬ r l} :=
    { toFun := fun l => ⟨⟨l.val.val, (P.deletedLineIntersection_eq_iff H l.val p).mp (by
          rw [← P.deletedParallelClassesEquiv_mk, l.property])⟩, l.val.property⟩
      invFun := fun l =>
        let m : (P.deleteLine H).Line := ⟨l.val.val, l.property⟩
        ⟨m, (P.deletedParallelClassesEquiv H).injective
          ((P.deletedParallelClassesEquiv_mk H m).trans
            ((P.deletedLineIntersection_eq_iff H m p).mpr l.val.property))⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e]
  omega

/-- The common order, incidence Gram matrix, and affine deletion counts of a finite plane. -/
theorem order_incidence_and_deletion :
    ∃ q : ℕ, 2 ≤ q ∧
      P.HasOrder q ∧
      (∀ p : P.Point, Nat.card {l : P.Line // P.Incident p l} = q + 1) ∧
      Nat.card P.Point = q ^ 2 + q + 1 ∧
      Nat.card P.Line = q ^ 2 + q + 1 ∧
      (∀ [Fintype P.Point] [DecidableEq P.Line],
        P.incidenceMatrix * P.incidenceMatrix.transpose =
          (q : ℤ) • (1 : Matrix P.Line P.Line ℤ) + Matrix.of (fun _ _ => 1) ∧
        P.rationalIncidenceMatrix * P.rationalIncidenceMatrix.transpose =
          (q : ℚ) • (1 : Matrix P.Line P.Line ℚ) + Matrix.of (fun _ _ => 1)) ∧
      ∀ H : P.Line,
        let I := P.deleteLine H
        (∃ A : AffinePlane.{u, v}, A.toIncidenceStructure = I) ∧
        Nat.card I.Point = q ^ 2 ∧
        Nat.card (P.DeletedParallelClasses H) = q + 1 ∧
        (∀ c : P.DeletedParallelClasses H,
          Nat.card {l : I.Line // Quot.mk I.Parallel l = c} = q) ∧
        ∃ e : P.DeletedParallelClasses H ≃ {p : P.Point // P.Incident p H},
          ∀ l : I.Line, e (Quot.mk I.Parallel l) = P.deletedLineIntersection H l := by
  obtain ⟨q, hq, h⟩ := P.exists_order
  obtain ⟨hp, hl⟩ := P.card_points_and_lines q h
  refine ⟨q, hq, h, P.card_pencil q h, hp, hl, ?_, ?_⟩
  · intro _ _
    exact ⟨P.incidenceMatrix_mul_transpose q h, P.rationalIncidenceMatrix_mul_transpose q h⟩
  · intro H
    refine ⟨P.deleteLine_isAffine H, P.card_deleteLine_points q h H, ?_,
      P.card_deletedParallelClass q h H, P.exists_deletedParallelClassesEquiv H⟩
    exact (Nat.card_congr (P.deletedParallelClassesEquiv H)).trans (h H)

end JointGeometry.ProjectivePlane
