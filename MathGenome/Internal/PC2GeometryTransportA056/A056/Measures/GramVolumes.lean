import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.GramVolumes
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.JacobianData
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C01_LEBESGUE_NORMALIZATION
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C01_HAUSDORFF
import Mathlib.Analysis.InnerProductSpace.NormDet

open Module MeasureTheory
open scoped ENNReal NNReal
namespace A056.GramVolumes

variable {V W X Y : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]

theorem column_eq (A : V →L[ℝ] W) : columnJacobian A = A.toLinearMap.normDet := by
  rw [columnJacobian, ← LinearMap.normDet_sq]
  exact Real.sqrt_sq A.toLinearMap.normDet_nonneg

theorem row_eq (A : V →L[ℝ] W) : rowJacobian A = A.toLinearMap.adjoint.normDet := by
  rw [rowJacobian, ← Real.sqrt_sq A.toLinearMap.adjoint.normDet_nonneg]
  have h := A.toLinearMap.adjoint.normDet_sq
  rw [LinearMap.adjoint_adjoint] at h
  exact congrArg Real.sqrt h.symm


theorem coordinates : GramSpec.coordinates := by
  intro V W X Y _ _ _ _ _ _ _ _ _ _ _ _ A u v B
  have hB : B.toLinearMap = v.toLinearMap ∘ₗ A.toLinearMap ∘ₗ u.toLinearMap := rfl
  constructor
  · unfold columnJacobian
    rw [hB, LinearMap.adjoint_comp, LinearMap.adjoint_comp,
      u.adjoint_toLinearMap_eq_symm, v.adjoint_toLinearMap_eq_symm]
    apply congrArg Real.sqrt
    refine Eq.trans ?_ (LinearMap.det_conj (A.toLinearMap.adjoint ∘ₗ A.toLinearMap)
      u.symm.toLinearEquiv)
    apply congrArg LinearMap.det
    ext x
    simp
  · unfold rowJacobian
    rw [hB, LinearMap.adjoint_comp, LinearMap.adjoint_comp,
      u.adjoint_toLinearMap_eq_symm, v.adjoint_toLinearMap_eq_symm]
    apply congrArg Real.sqrt
    refine Eq.trans ?_ (LinearMap.det_conj (A.toLinearMap ∘ₗ A.toLinearMap.adjoint)
      v.toLinearEquiv)
    apply congrArg LinearMap.det
    ext x
    simp

theorem square : GramSpec.square := by
  intro V _ _ _ A
  have h := (column_eq A).trans A.toLinearMap.normDet_eq_abs_det
  refine ⟨h, Eq.trans ?_ h⟩
  rw [rowJacobian, columnJacobian, LinearMap.det_comp, LinearMap.det_comp, mul_comm]

theorem rankLoss : GramSpec.rankLoss := by
  intro V W _ _ _ _ _ _ A
  rw [column_eq, row_eq]
  constructor
  · exact A.toLinearMap.normDet_eq_zero_tfae.out 1 4
  · rw [← A.toLinearMap.finrank_range_adjoint]
    exact A.toLinearMap.adjoint.normDet_eq_zero_tfae.out 1 4

theorem image : GramSpec.image := by
  intro m n A s
  have h := A.toLinearMap.hausdorffMeasure_image s
  rw [finrank_euclideanSpace_fin] at h
  rw [column_eq, ← H_eq_lebesgueVolume]
  simp only [H, Measure.smul_apply, smul_eq_mul]
  rw [mul_left_comm (ENNReal.ofReal _)]
  exact congrArg (c m * ·) h

theorem nullRange : GramSpec.nullRange := by
  intro m n A h
  have hz := (rankLoss A).1.mpr (by rwa [finrank_euclideanSpace_fin])
  rw [← Set.image_univ, image, hz, ENNReal.ofReal_zero, zero_mul]

-- The norm inequality makes B constant on the fibers of A, even at deficient rank.
private theorem upper {m n : ℕ} (A B : E m →L[ℝ] E n) (K : ℝ≥0)
    (h : ∀ x, ‖B x‖ ≤ K * ‖A x‖) :
    columnJacobian B ≤ (K : ℝ) ^ m * columnJacobian A := by
  let s := Metric.ball (0 : E m) 1
  let g := fun y => B (Function.invFun A y)
  have hg (x : E m) : g (A x) = B x := by
    have a : A (Function.invFun A (A x)) = A x := Function.invFun_eq ⟨x, rfl⟩
    have b := h (Function.invFun A (A x) - x)
    rw [map_sub, map_sub, a, sub_self, norm_zero, mul_zero] at b
    exact sub_eq_zero.mp (norm_le_zero_iff.mp b)
  have lip : LipschitzOnWith K g (A '' s) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨x, _, rfl⟩ _ ⟨y, _, rfl⟩
    rw [hg, hg, dist_eq_norm, dist_eq_norm, ← map_sub, ← map_sub]
    exact h _
  have eq : g '' (A '' s) = B '' s := by
    rw [Set.image_image]
    simp_rw [hg]
  have bound := H_image_le_lipschitz lip (Nat.cast_nonneg m)
  rw [eq, image, image, ENNReal.rpow_natCast, (lebesgueVolume_unitBalls (0 : E m)).1,
    ← mul_assoc] at bound
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (pow_nonneg K.coe_nonneg m)
    (columnJacobian_nonneg A))).mp
  rw [ENNReal.ofReal_mul (pow_nonneg K.coe_nonneg m), ENNReal.ofReal_pow K.coe_nonneg]
  simpa using (ENNReal.mul_le_mul_iff_left (ω_pos m).ne' (ω_lt_top m).ne).mp bound

theorem comparison : GramSpec.comparison := by
  intro m n A B L hL h
  have hp : 0 < L := lt_of_lt_of_le zero_lt_one hL
  constructor
  · rw [inv_pow, inv_mul_le_iff₀ (pow_pos hp m)]
    exact upper B A ⟨L, hp.le⟩ fun x => (inv_mul_le_iff₀ hp).mp (h x).1
  · exact upper A B ⟨L, hp.le⟩ fun x => (h x).2

end A056.GramVolumes
