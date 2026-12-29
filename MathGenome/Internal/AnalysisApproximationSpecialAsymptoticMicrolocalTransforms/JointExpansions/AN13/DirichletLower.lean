import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.Periodic
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.DirichletLower
import MathGenome.Internal.FourierSobolev.P102.Periodic.DirichletOperatorNorms
import MathGenome.Internal.FourierSobolev.P102.Periodic.Dini
import Mathlib.NumberTheory.Harmonic.Bounds

noncomputable section
open MeasureTheory
namespace JointExpansions.AN13.DirichletLower
open Periodic
open P102.Periodic (dirichletFunctional dirichletFunctional_apply norm_dirichletFunctional)

local notation "T" => (2 * Real.pi)
local notation "V" => C(Periodic.Circle, ℝ)

private def sumLinear (n : ℕ) : V →ₗ[ℝ] V where
  toFun f := ⟨fun x => dirichletFunctional T n x f, by
    have hc : Continuous (P102.Periodic.partialSum T n (fun y => (f y : ℂ))) := by
      unfold P102.Periodic.partialSum
      fun_prop
    simpa only [Function.comp_def, ← dirichletFunctional_apply, Complex.ofReal_re]
      using Complex.continuous_re.comp hc⟩
  map_add' f g := by
    ext x
    exact map_add (dirichletFunctional T n x) f g
  map_smul' a f := by
    ext x
    exact map_smul (dirichletFunctional T n x) a f

private theorem sum_bound (n : ℕ) (f : V) :
    ‖sumLinear n f‖ ≤ (∫ y, ‖dirichletKernel n y‖ ∂haar) * ‖f‖ := by
  apply (ContinuousMap.norm_le _ (mul_nonneg
    (integral_nonneg fun _ => norm_nonneg _) (norm_nonneg f))).mpr
  intro x
  rw [← norm_dirichletFunctional T n x]
  exact (dirichletFunctional T n x).le_opNorm f

def realPartialSum (n : ℕ) : V →L[ℝ] V :=
  (sumLinear n).mkContinuous _ (sum_bound n)

theorem norm_realPartialSum (n : ℕ) :
    ‖realPartialSum n‖ = ∫ y, ‖dirichletKernel n y‖ ∂haar := by
  apply le_antisymm
  · exact (realPartialSum n).opNorm_le_bound
      (integral_nonneg fun _ => norm_nonneg _) (sum_bound n)
  · rw [← norm_dirichletFunctional T n 0]
    apply (dirichletFunctional T n 0).opNorm_le_bound (norm_nonneg (realPartialSum n))
    intro f
    exact ((realPartialSum n f).norm_coe_le_norm 0).trans ((realPartialSum n).le_opNorm f)

theorem dirichletLower : Specs.JointExpansions.AN13.DirichletLower.dirichletLower := by
  refine ⟨T⁻¹, by positivity, fun n => ?_⟩
  refine ⟨P102.Periodic.continuous_dirichletKernel T n,
    P102.Periodic.dirichletKernel_ofReal_re T n,
    P102.Periodic.dirichletKernel_neg T n,
    P102.Periodic.dirichletKernel_zero T n,
    P102.Periodic.dirichletKernel_sine_quotient n,
    fun f hf => P102.Periodic.partialSum_eq_convolution T f hf n,
    realPartialSum n, fun f x => dirichletFunctional_apply T n x f,
    norm_realPartialSum n, ?_⟩
  rw [norm_realPartialSum, inv_mul_le_iff₀ (by positivity : 0 < T)]
  apply le_trans _ (P102.Periodic.harmonic_le_mul_integral_norm_dirichletKernel T n)
  rw [Finset.sum_range_succ]
  apply le_add_of_le_of_nonneg _ (by positivity)
  simpa only [harmonic, Rat.cast_add, Rat.cast_one, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, Nat.cast_add,
    Nat.cast_one, one_div] using log_add_one_le_harmonic n

end JointExpansions.AN13.DirichletLower
