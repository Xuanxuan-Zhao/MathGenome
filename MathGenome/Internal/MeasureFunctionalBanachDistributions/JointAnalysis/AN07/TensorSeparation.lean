import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.TensorSeparation
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.C04_01
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.D03_01
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Topology.Algebra.Module.FiniteDimension

open scoped TensorProduct

namespace JointAnalysis.AN07.TensorSeparation
open D03_01

private theorem separateWithExtension {𝕜 E F : Type*} [RCLike 𝕜]
    [AddCommGroup E] [AddCommGroup F] [Module 𝕜 E] [Module 𝕜 F]
    [TopologicalSpace E] [TopologicalSpace F] [T2Space E]
    [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
    (extend : ∀ (M : Submodule 𝕜 E) (f : M →L[𝕜] 𝕜),
      ∃ φ : E →L[𝕜] 𝕜, ∀ m : M, φ m = f m)
    (detect : ∀ y : F, y ≠ 0 → ∃ ψ : F →L[𝕜] 𝕜, ψ y ≠ 0)
    (u : E ⊗[𝕜] F) (hu : u ≠ 0) :
    ∃ (φ : E →L[𝕜] 𝕜) (ψ : F →L[𝕜] 𝕜), productEval φ ψ u ≠ 0 := by
  classical
  let b := Module.Free.chooseBasis 𝕜 E
  obtain ⟨c, hc⟩ := TensorProduct.eq_repr_basis_left b u
  have hs : c.support.Nonempty := by
    by_contra he
    apply hu
    rw [← hc, Finsupp.sum, Finset.not_nonempty_iff_eq_empty.mp he, Finset.sum_empty]
  obtain ⟨j, hj⟩ := hs
  obtain ⟨ψ, hψ⟩ := detect (c j) (Finsupp.mem_support_iff.mp hj)
  -- Only the restriction to this finite span needs to be continuous.
  let M := Submodule.span 𝕜 (b '' (c.support : Set _))
  let : FiniteDimensional 𝕜 M :=
    FiniteDimensional.span_of_finite 𝕜 (c.support.finite_toSet.image b)
  let f := (b.coord j).domRestrict M
  obtain ⟨φ, hφ⟩ := extend M ⟨f, f.continuous_of_finiteDimensional⟩
  have eval (i) (hi : i ∈ c.support) : φ (b i) = if i = j then 1 else 0 := by
    have hm : b i ∈ M := Submodule.subset_span ⟨i, hi, rfl⟩
    exact (hφ ⟨b i, hm⟩).trans (b.repr_self_apply i j)
  refine ⟨φ, ψ, ?_⟩
  rw [← hc, Finsupp.sum, map_sum, Finset.sum_eq_single_of_mem j hj]
  · simpa [eval j hj] using hψ
  · intro i hi hij
    rw [productEval_tmul, eval i hi, ite_eq_right hij, zero_mul]

theorem separates : TensorSeparationSpec.Separates := by
  intro 𝕜 E F _ _ _ _ _ _ _ _ _ _ _ _ _ hE hF
  let := hE.1.1
  let := hE.1.2
  apply separateWithExtension (C04_01.continuousExtension 𝕜 E hE)
  intro y hy
  obtain ⟨ψ, hψ⟩ := C04_01.separatesPoints 𝕜 F hF y 0 hy
  exact ⟨ψ, by simpa using hψ⟩

private theorem scaleTest {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] (φ : E →L[𝕜] 𝕜) :
    ∃ a : 𝕜, a ≠ 0 ∧ ‖a • φ‖ ≤ 1 := by
  have hp : 0 < ‖φ‖ + 1 := by positivity
  refine ⟨((‖φ‖ + 1 : ℝ) : 𝕜)⁻¹, inv_ne_zero (RCLike.ofReal_ne_zero.mpr hp.ne'), ?_⟩
  rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hp, inv_mul_le_iff₀ hp, mul_one]
  exact le_add_of_nonneg_right zero_le_one

theorem normedSeparates : TensorSeparationSpec.NormedSeparates := by
  intro 𝕜 E F _ _ _ _ _ u hu
  have extend (M : Submodule 𝕜 E) (f : M →L[𝕜] 𝕜) :
      ∃ φ : E →L[𝕜] 𝕜, ∀ m : M, φ m = f m := by
    obtain ⟨φ, hφ, _⟩ := C04_01.normExtension 𝕜 E M f
    exact ⟨φ, hφ⟩
  have detect (y : F) (hy : y ≠ 0) : ∃ ψ : F →L[𝕜] 𝕜, ψ y ≠ 0 := by
    obtain ⟨ψ, hψ, _⟩ := C04_01.normingTest 𝕜 F (normSeminorm 𝕜 F) continuous_norm y
    exact ⟨ψ, hψ.trans_ne (RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hy))⟩
  obtain ⟨φ, ψ, h⟩ := separateWithExtension extend detect u hu
  obtain ⟨a, ha, hφ⟩ := scaleTest φ
  obtain ⟨b, hb, hψ⟩ := scaleTest ψ
  have hscale : productEval (a • φ) (b • ψ) = (a * b) • productEval φ ψ := by
    apply TensorProduct.ext'
    intro x y
    simp only [productEval_tmul, LinearMap.smul_apply, smul_apply, smul_eq_mul]
    exact mul_mul_mul_comm _ _ _ _
  refine ⟨a • φ, b • ψ, hφ, hψ, ?_⟩
  change productEval (a • φ) (b • ψ) u ≠ 0
  rw [hscale, LinearMap.smul_apply, smul_eq_mul]
  exact mul_ne_zero (mul_ne_zero ha hb) h

end JointAnalysis.AN07.TensorSeparation
