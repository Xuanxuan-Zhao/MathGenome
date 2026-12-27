import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.FiniteRankTensor
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.C06_01
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.Approximable
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Topology.Algebra.Module.FiniteDimension

noncomputable section
open scoped TensorProduct
namespace JointAnalysis.AN08.FiniteRankTensor
open AN07 AN07.D03_01 AN07.TensorEstimates AN07.TensorTopologySpec C06_01

variable (𝕜 X Y : Type*) [RCLike 𝕜] [NormedAddCommGroup X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 X] [NormedSpace 𝕜 Y]

def J : (X →L[𝕜] 𝕜) ⊗[𝕜] Y →ₗ[𝕜] (X →L[𝕜] Y) :=
  FiniteRankTensorSpec.mapValue 𝕜 X Y

variable {𝕜 X Y}

@[simp] theorem J_tmul (f : X →L[𝕜] 𝕜) (y : Y) (x : X) :
    J 𝕜 X Y (f ⊗ₜ[𝕜] y) x = f x • y := rfl

theorem J_sum (n : ℕ) (f : Fin n → X →L[𝕜] 𝕜) (y : Fin n → Y) (x : X) :
    J 𝕜 X Y (∑ i, f i ⊗ₜ[𝕜] y i) x = ∑ i, f i x • y i := by
  simp only [map_sum, sum_apply, J_tmul]

theorem range_J : LinearMap.range (J 𝕜 X Y) = finiteRank 𝕜 X Y := by
  apply le_antisymm
  · rintro _ ⟨u, rfl⟩
    induction u with
    | tmul f y =>
      rw [mem_finiteRank_iff]
      apply Submodule.finiteDimensional_of_le (S₂ := Submodule.span 𝕜 {y})
      rintro _ ⟨x, rfl⟩
      exact Submodule.smul_mem _ (f x) (Submodule.subset_span (Set.mem_singleton y))
    | add u v hu hv =>
      rw [map_add]
      exact Submodule.add_mem _ hu hv
  · intro T hT
    let R := LinearMap.range T.toLinearMap
    let : FiniteDimensional 𝕜 R := (mem_finiteRank_iff T).mp hT
    let b := Module.finBasis 𝕜 R
    let S := T.codRestrict R (fun x => ⟨x, rfl⟩)
    let f := fun i => (LinearMap.toContinuousLinearMap (b.coord i)).comp S
    refine ⟨∑ i, f i ⊗ₜ[𝕜] (b i : Y), ?_⟩
    ext x
    rw [J_sum]
    have h := congrArg R.subtype (b.sum_repr (S x))
    rw [map_sum] at h
    exact h

theorem test_J (φ : (X →L[𝕜] 𝕜) →L[𝕜] 𝕜) (g : Y →L[𝕜] 𝕜)
    (u : (X →L[𝕜] 𝕜) ⊗[𝕜] Y) :
    productEval φ g u = φ (g.comp (J 𝕜 X Y u)) := by
  induction u with
  | tmul f y =>
    have h : g.comp (J 𝕜 X Y (f ⊗ₜ[𝕜] y)) = g y • f := by
      ext x
      simp [mul_comm]
    rw [productEval_tmul, h, map_smul, smul_eq_mul, mul_comm]
  | add u v hu hv =>
    rw [map_add, map_add, ContinuousLinearMap.comp_add, map_add, hu, hv]

theorem norm_J (u : (X →L[𝕜] 𝕜) ⊗[𝕜] Y) :
    ‖J 𝕜 X Y u‖ = epsNorm u := by
  let p := normSeminorm 𝕜 (X →L[𝕜] 𝕜)
  let q := normSeminorm 𝕜 Y
  apply le_antisymm
  · have hn : 0 ≤ epsNorm u :=
      test_le_injective p q (testBounds p q u).1
    apply ContinuousLinearMap.opNorm_le_bound _ hn
    intro x
    obtain ⟨g, hg, hx⟩ := exists_dual_vector'' 𝕜 (J 𝕜 X Y u x)
    obtain ⟨φ, hφ, he⟩ := exists_dual_vector'' 𝕜 (g.comp (J 𝕜 X Y u))
    have h := eval_le_injective p q ((mem_normDisk φ).mpr hφ) ((mem_normDisk g).mpr hg) u
    rw [test_J, he, RCLike.norm_ofReal, abs_norm] at h
    have h' := (g.comp (J 𝕜 X Y u)).le_opNorm x
    rw [ContinuousLinearMap.comp_apply, hx, RCLike.norm_ofReal, abs_norm] at h'
    exact h'.trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  · refine csSup_le (s := TensorEstimatesSpec.tests p q u) ⟨0, (testBounds p q u).1⟩ ?_
    rintro _ ⟨φ, hφ, g, hg, rfl⟩
    change ‖productEval φ g u‖ ≤ _
    rw [test_J]
    exact (hφ _).trans ((g.opNorm_comp_le _).trans
      (mul_le_of_le_one_left (norm_nonneg _) ((mem_normDisk g).mp hg)))

theorem injective_J : Function.Injective (J 𝕜 X Y) := by
  intro u v h
  apply sub_eq_zero.mp
  have hz : ‖J 𝕜 X Y (u - v)‖ = 0 := by rw [map_sub, h, sub_self, norm_zero]
  rw [norm_J] at hz
  exact (D03_02.tensorCore false 𝕜 (X →L[𝕜] 𝕜) Y).norm_eq_zero_iff _ |>.mp hz

theorem identification : FiniteRankTensorSpec.identification := by
  intro 𝕜 X Y _ _ _ _ _
  exact ⟨J_sum, range_J, norm_J, injective_J⟩

end JointAnalysis.AN08.FiniteRankTensor
