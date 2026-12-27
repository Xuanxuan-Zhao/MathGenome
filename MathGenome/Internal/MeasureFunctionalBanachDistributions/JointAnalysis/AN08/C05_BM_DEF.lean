import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.C05_BM_DEF

noncomputable section
namespace JointAnalysis.AN08.BM
universe u v w

/-- Linear isometry classes in a fixed positive dimension. -/
def classes (K : Type u) [RCLike K] (n : ℕ) [NeZero n] :=
  Quotient (CoordinateNorm.isometrySetoid K n)

/-- Banach–Mazur distance, used on nonzero spaces of equal finite dimension. -/
def distance (K : Type u) [RCLike K]
    (E : Type v) [NormedAddCommGroup E] [NormedSpace K E]
    (F : Type w) [NormedAddCommGroup F] [NormedSpace K F] : ℝ :=
  sInf (Set.range fun T : E ≃L[K] F => ‖T.toContinuousLinearMap‖ * ‖T.symm.toContinuousLinearMap‖)

section
variable {K : Type u} [RCLike K]
    {E : Type v} [NormedAddCommGroup E] [NormedSpace K E]
    {F : Type w} [NormedAddCommGroup F] [NormedSpace K F]

theorem bounds (T : E ≃L[K] F) {D : ℝ} (h : ‖T.toContinuousLinearMap‖ ≤ 1)
    (hi : ‖T.symm.toContinuousLinearMap‖ ≤ D) (x : E) :
    ‖T x‖ ≤ ‖x‖ ∧ ‖x‖ ≤ D * ‖T x‖ := by
  constructor
  · calc
      ‖T x‖ ≤ ‖T.toContinuousLinearMap‖ * ‖x‖ := T.toContinuousLinearMap.le_opNorm x
      _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right h (norm_nonneg _)
      _ = ‖x‖ := one_mul _
  · calc
      ‖x‖ = ‖T.symm (T x)‖ := by rw [T.symm_apply_apply]
      _ ≤ ‖T.symm.toContinuousLinearMap‖ * ‖T x‖ := T.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ D * ‖T x‖ := mul_le_mul_of_nonneg_right hi (norm_nonneg _)

theorem rescale (T : E ≃L[K] F) (a : Kˣ) :
    ‖(a • T).toContinuousLinearMap‖ = ‖(a : K)‖ * ‖T.toContinuousLinearMap‖ ∧
    ‖(a • T).symm.toContinuousLinearMap‖ = ‖(a : K)‖⁻¹ * ‖T.symm.toContinuousLinearMap‖ ∧
    ‖(a • T).toContinuousLinearMap‖ * ‖(a • T).symm.toContinuousLinearMap‖ =
      ‖T.toContinuousLinearMap‖ * ‖T.symm.toContinuousLinearMap‖ := by
  change ‖(a : K) • T.toContinuousLinearMap‖ = _ ∧
    ‖(↑a⁻¹ : K) • T.symm.toContinuousLinearMap‖ = _ ∧
    ‖(a : K) • T.toContinuousLinearMap‖ * ‖(↑a⁻¹ : K) • T.symm.toContinuousLinearMap‖ = _
  rw [norm_smul, norm_smul, Units.val_inv_eq_inv_val, norm_inv]
  exact ⟨rfl, rfl, by rw [mul_mul_mul_comm, mul_inv_cancel₀ (norm_ne_zero_iff.mpr a.ne_zero),
    one_mul]⟩
end

theorem coordinates (K : Type u) [RCLike K]
    (E : Type v) [NormedAddCommGroup E] [NormedSpace K E] [FiniteDimensional K E]
    {n : ℕ} [NeZero n] (h : Module.finrank K E = n) :
    ∃ p : CoordinateNorm K n, Nonempty (p.Space ≃ₗᵢ[K] E) := by
  let e : (Fin n → K) ≃ₗ[K] E := LinearEquiv.ofFinrankEq _ _
    (by rw [Module.finrank_fin_fun, h])
  letI pullback : Norm (Fin n → K) := ⟨fun x => ‖e x‖⟩
  let p : CoordinateNorm K n :=
    { val := pullback
      core := {
        norm_nonneg := fun x => norm_nonneg (e x)
        norm_smul := fun c x => show ‖e (c • x)‖ = ‖c‖ * ‖e x‖ by rw [map_smul, norm_smul]
        norm_triangle := fun x y => show ‖e (x + y)‖ ≤ ‖e x‖ + ‖e y‖ by
          rw [map_add]
          exact norm_add_le _ _
        norm_eq_zero_iff := fun x => show ‖e x‖ = 0 ↔ x = 0 by
          rw [norm_eq_zero, map_eq_zero_iff e e.injective] } }
  exact ⟨p, ⟨{ toLinearEquiv := e, norm_map' := fun _ => rfl }⟩⟩

end JointAnalysis.AN08.BM
