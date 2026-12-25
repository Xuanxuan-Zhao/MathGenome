import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_SideCoordinates
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_C01_05
import Mathlib.LinearAlgebra.Matrix.ToLin

open scoped BigOperators

namespace JointGeometry.GEO03

/-- Rows in the plane of coordinate sum one are linearly independent exactly
when they are affinely independent. -/
private theorem affineIndependent_iff_det_ne_zero (p : Fin 3 → Fin 3 → ℝ)
    (hp : ∀ i, ∑ j, p i j = 1) :
    AffineIndependent ℝ p ↔ (Matrix.of p).det ≠ 0 := by
  have h :
      AffineIndependent ℝ p ↔ LinearIndependent ℝ p := by
    rw [affineIndependent_iff_of_fintype, Fintype.linearIndependent_iff]
    constructor
    · intro hind w hw
      have hsum : ∑ i, w i = 0 := calc
        ∑ i, w i = ∑ i, w i * ∑ j, p i j := by simp [hp]
        _ = ∑ j, (∑ i, w i • p i) j := by
          simp only [Finset.mul_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          exact Finset.sum_comm
        _ = 0 := by
          rw [hw]
          simp
      exact hind w hsum (by simpa only [Finset.weightedVSub_eq_linear_combination _ hsum] using hw)
    · intro hind w hsum hw
      exact hind w (by simpa only [Finset.weightedVSub_eq_linear_combination _ hsum] using hw)
  rw [h]
  change LinearIndependent ℝ (Matrix.of p).row ↔ _
  rw [← Matrix.vecMul_injective_iff, Matrix.vecMul_injective_iff_isUnit,
    Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

variable {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P]

/-- Directed Menelaus with the side ratios ordered as BD/DC, CE/EA, and AF/FB. -/
theorem directed_menelaus {A B C D E F : P} (h : IsDirectedTriangle A B C D E F) :
    Collinear ℝ ({D, E, F} : Set P) ↔
      directedRatio h.2.1 * directedRatio h.2.2.1 * directedRatio h.2.2.2 = -1 := by
  obtain ⟨c, hc, hinj, hrange, _, _⟩ := exists_frameCoordinates ![A, B, C] h.1
  obtain ⟨⟨hD, _, hd, rD⟩, ⟨hE, _, he, rE⟩, ⟨hF, _, hf, rF⟩⟩ :=
    cyclic_side_coordinates h c hc
  let tD := sideParameter h.2.1
  let tE := sideParameter h.2.2.1
  let tF := sideParameter h.2.2.2
  have hcoords : c ∘ (![D, E, F] : Fin 3 → P) = ![c D, c E, c F] := by
    funext i
    fin_cases i <;> rfl
  have hsum (i : Fin 3) : ∑ j, (![c D, c E, c F] i) j = 1 := by
    rw [← hcoords]
    exact (hrange _).mp ⟨_, rfl⟩
  rw [collinear_iff_not_affineIndependent_set, ← c.affineIndependent_iff hinj, hcoords,
    affineIndependent_iff_det_ne_zero _ hsum, not_ne_iff]
  have hdet : (Matrix.of ![c D, c E, c F]).det =
      (1 - tD) * (1 - tE) * (1 - tF) + tD * tE * tF := by
    rw [Matrix.det_fin_three, hD, hE, hF]
    simp [Matrix.of_apply, tD, tE, tF]
  rw [hdet, rD, rE, rF, hD, hE, hF]
  change (1 - tD) * (1 - tE) * (1 - tF) + tD * tE * tF = 0 ↔
    tD / (1 - tD) * (tE / (1 - tE)) * (tF / (1 - tF)) = -1
  rw [div_mul_div_comm, div_mul_div_comm, div_eq_iff (mul_ne_zero (mul_ne_zero hd he) hf)]
  constructor <;> intro hzero <;> linarith only [hzero]

end JointGeometry.GEO03
