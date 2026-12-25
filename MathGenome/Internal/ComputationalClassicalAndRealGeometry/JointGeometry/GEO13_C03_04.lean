import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Separation
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StateQuotient
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_C03_04
import Mathlib.Analysis.InnerProductSpace.Completion

namespace JointGeometry.GEO13

open scoped BigOperators InnerProductSpace
open UniformSpace MvPolynomial

/-- A normalized positive state has a representation by commuting bounded
coordinate multiplication operators on a real Hilbert space. -/
theorem separating_states_and_coordinate_operators :
    Specs.JointGeometry.GEO13.separating_states_and_coordinate_operators := by
  refine ⟨exists_separating_state, ?_⟩
  intro n M hM B hB hball L hone hL
  obtain ⟨Q⟩ := state_quotient_exists M L B hM hone hL hB hball
  let E := StateQuotient L
  let : NormedAddCommGroup E := Q.core.toNormedAddCommGroup
  let : InnerProductSpace ℝ E := InnerProductSpace.ofCore Q.core.toCore
  let mk : MvPolynomial (Fin n) ℝ →ₗ[ℝ] E := (stateRadical L).mkQ
  let e : Completion E := (mk 1 : E)
  have hbound (j : Fin n) (u : E) : ‖Q.coord j u‖ ≤ Real.sqrt B * ‖u‖ := by
    have hs : ‖Q.coord j u‖ ^ 2 ≤ B * ‖u‖ ^ 2 := Q.coord_norm_sq_le j u
    apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    rwa [mul_pow, Real.sq_sqrt hB.le]
  let S (j : Fin n) : E →L[ℝ] E := (Q.coord j).mkContinuous (Real.sqrt B) (hbound j)
  let T (j : Fin n) : Completion E →L[ℝ] Completion E := (S j).completion
  have T_coe (j : Fin n) (u : E) : T j (u : Completion E) = (Q.coord j u : E) :=
    (S j).completion_apply_coe u
  have T_mk (j : Fin n) (a : MvPolynomial (Fin n) ℝ) :
      T j (mk a : Completion E) = (mk (X j * a) : Completion E) := by
    rw [T_coe, Q.coord_mk j a]
  have T_norm (j : Fin n) : ‖T j‖ ≤ Real.sqrt B := by
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro u
    induction u using Completion.induction_on with
    | hp => exact isClosed_le (by fun_prop) (by fun_prop)
    | ih u => simpa only [T_coe, Completion.norm_coe] using hbound j u
  have T_selfAdjoint (j : Fin n) : IsSelfAdjoint (T j) := by
    apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    intro u v
    induction u, v using Completion.induction_on₂ with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih u v =>
      change ⟪T j (u : Completion E), (v : Completion E)⟫_ℝ =
        ⟪(u : Completion E), T j (v : Completion E)⟫_ℝ
      simpa only [T_coe, Completion.inner_coe] using Q.coord_symmetric j u v
  have T_comm (i j : Fin n) : Commute (T i) (T j) := by
    apply ContinuousLinearMap.ext
    intro u
    change T i (T j u) = T j (T i u)
    induction u using Completion.induction_on with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih u =>
      rw [T_coe, T_coe, T_coe, T_coe]
      exact congrArg (fun x : E => (x : Completion E)) (LinearMap.congr_fun (Q.coord_commute i j) u)
  let A := Algebra.adjoin ℝ (Set.range T)
  let : IsMulCommutative A := Algebra.isMulCommutative_adjoin ℝ (by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _
    exact T_comm i j)
  let : CommRing A := { (inferInstance : Ring A) with mul_comm := IsMulCommutative.is_comm.comm }
  let Y (j : Fin n) : A := ⟨T j, Algebra.subset_adjoin (Set.mem_range_self j)⟩
  let F : MvPolynomial (Fin n) ℝ →ₐ[ℝ] (Completion E →L[ℝ] Completion E) := A.val.comp (aeval Y)
  have F_X (j : Fin n) : F (X j) = T j := by
    change A.val (aeval Y (X j)) = T j
    rw [aeval_X]
    rfl
  have F_action (a b : MvPolynomial (Fin n) ℝ) :
      F a (mk b : Completion E) = (mk (a * b) : Completion E) := by
    induction a using MvPolynomial.induction_on generalizing b with
    | C r =>
      rw [show C r = algebraMap ℝ (MvPolynomial (Fin n) ℝ) r from rfl, F.commutes,
        Algebra.algebraMap_eq_smul_one, ← MvPolynomial.C_eq_algebraMap,
        MvPolynomial.C_mul', map_smul, Completion.coe_smul]
      rfl
    | add a c ha hc =>
      rw [map_add, add_apply, ha, hc, add_mul, map_add,
        Completion.coe_add]
    | mul_X a j ha =>
      rw [map_mul]
      change F a (F (X j) (mk b : Completion E)) =
        (mk ((a * X j) * b) : Completion E)
      rw [F_X, T_mk, ha, mul_assoc]
  refine ⟨Completion E, inferInstance, inferInstance, inferInstance, T, e, F, F_X, T_comm,
    fun j => ⟨T_selfAdjoint j, T_norm j⟩, ?_, ?_⟩
  · rw [show ‖e‖ = ‖(mk 1 : E)‖ from Completion.norm_coe _]
    exact Q.norm_one
  · intro a
    change L a = ⟪F a (mk 1 : Completion E), (mk 1 : Completion E)⟫_ℝ
    rw [F_action, mul_one, Completion.inner_coe]
    change L a = Q.core.inner ((stateRadical L).mkQ a) ((stateRadical L).mkQ 1)
    rw [Q.inner_mk, mul_one]

end JointGeometry.GEO13
