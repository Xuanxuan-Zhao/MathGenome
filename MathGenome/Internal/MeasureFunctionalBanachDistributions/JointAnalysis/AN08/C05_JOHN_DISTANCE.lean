import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.JohnCoordinates
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.LpDistance

open scoped ENNReal
namespace JointAnalysis.AN08.BM
universe u

theorem johnDistance (n : ℕ) [NeZero n] (X : Type u) [NormedAddCommGroup X]
    [NormedSpace ℝ X] [FiniteDimensional ℝ X] (hd : Module.finrank ℝ X = n) :
    distance ℝ X (EuclideanSpace ℝ (Fin n)) ≤ Real.sqrt n := by
  obtain ⟨e, _, _, he⟩ := John.existsJohnCoordinates X hd
  let T := e.symm.toContinuousLinearEquiv
  have hn : 0 < n := NeZero.pos n
  have hf : ‖T.toContinuousLinearMap‖ ≤ Real.sqrt n := by
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro x
    have h := (he (e.symm x)).1
    rw [e.apply_symm_apply, inv_mul_le_iff₀ (by positivity : 0 < Real.sqrt n)] at h
    exact h
  have hg : ‖T.symm.toContinuousLinearMap‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    rw [one_mul]
    exact (he x).2
  unfold distance
  have lb : BddBelow (Set.range fun S : X ≃L[ℝ] EuclideanSpace ℝ (Fin n) =>
      ‖S.toContinuousLinearMap‖ * ‖S.symm.toContinuousLinearMap‖) :=
    ⟨0, Set.forall_mem_range.mpr fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)⟩
  refine (csInf_le lb (Set.mem_range_self T)).trans ?_
  exact (mul_le_mul hf hg (norm_nonneg _) (Real.sqrt_nonneg _)).trans_eq (mul_one _)

theorem sharpLpDistance (n : ℕ) [NeZero n] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    distance ℝ (PiLp p (fun _ : Fin n => ℝ)) (EuclideanSpace ℝ (Fin n)) =
      (n : ℝ) ^ |1 / p.toReal - 1 / 2| :=
  lpDistance n p

theorem endpointDistances (n : ℕ) [NeZero n] :
    distance ℝ (PiLp ∞ (fun _ : Fin n => ℝ)) (EuclideanSpace ℝ (Fin n)) = Real.sqrt n ∧
    distance ℝ (PiLp 1 (fun _ : Fin n => ℝ)) (EuclideanSpace ℝ (Fin n)) = Real.sqrt n := by
  rw [sharpLpDistance, sharpLpDistance, Real.sqrt_eq_rpow]
  norm_num

end JointAnalysis.AN08.BM
