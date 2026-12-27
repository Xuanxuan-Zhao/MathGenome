import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.NuclearTensorBound
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.D03_04
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.D01_10
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Module

open scoped TensorProduct
noncomputable section
namespace JointAnalysis.AN07.NuclearTensorBound
open D03_01 Links

variable {𝕜 X Y Z : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]

def contract (φ : X →L[𝕜] 𝕜) : X ⊗[𝕜] Y →ₗ[𝕜] Y :=
  TensorProduct.lift (φ.toLinearMap.smulRight (LinearMap.id : Y →ₗ[𝕜] Y))

theorem contract_le (φ : X →L[𝕜] 𝕜) (u : X ⊗[𝕜] Y) :
    ‖contract φ u‖ ≤ ‖φ‖ * injective (normSeminorm 𝕜 X) (normSeminorm 𝕜 Y) u := by
  by_cases h : φ = 0
  · subst φ
    have hz : contract (0 : X →L[𝕜] 𝕜) u = 0 := by
      induction u with
      | tmul x y => exact zero_smul 𝕜 y
      | add a b ha hb => rw [map_add, ha, hb, zero_add]
    rw [hz, norm_zero, norm_zero, zero_mul]
  have hp := norm_pos_iff.mpr h
  let f := (‖φ‖ : 𝕜)⁻¹ • φ
  have hf : f ∈ dualDisk (normSeminorm 𝕜 X) := by
    intro x
    change ‖(‖φ‖ : 𝕜)⁻¹ • φ x‖ ≤ ‖x‖
    rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hp]
    exact (inv_mul_le_iff₀ hp).mpr (φ.le_opNorm x)
  obtain ⟨g, hg, hg'⟩ := C04_01.normingTest 𝕜 Y (normSeminorm 𝕜 Y)
    continuous_norm (contract φ u)
  have he (v : X ⊗[𝕜] Y) :
      productEval f g v = (‖φ‖ : 𝕜)⁻¹ * g (contract φ v) := by
    induction v with
    | tmul x y =>
      change ((‖φ‖ : 𝕜)⁻¹ * φ x) * g y = _ * g (φ x • y)
      rw [map_smul, smul_eq_mul, mul_assoc]
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb, mul_add]
  have ht := TensorEstimates.eval_le_injective (normSeminorm 𝕜 X) (normSeminorm 𝕜 Y)
    (φ := f) (ψ := g) hf hg' u
  change g (contract φ u) = (‖contract φ u‖ : 𝕜) at hg
  rw [he, hg, norm_mul, norm_inv, RCLike.norm_ofReal, abs_of_pos hp,
    RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)] at ht
  exact (inv_mul_le_iff₀ hp).mp ht

variable [CompleteSpace X] [CompleteSpace Z]

theorem expansion {T : X →L[𝕜] Z} {φ : ℕ → X →L[𝕜] 𝕜} {a : ℕ → Z}
    (h : IsNuclearRepresentation T φ a) (b : Z →ₗ[𝕜] Y →ₗ[𝕜] 𝕜)
    (hb : ∀ x y, ‖b x y‖ ≤ ‖x‖ * ‖y‖) (u : X ⊗[𝕜] Y) :
    HasSum (fun n => b (a n) (contract (φ n) u))
      (TensorProduct.lift b (TensorProduct.map T.toLinearMap LinearMap.id u)) := by
  induction u with
  | tmul x y =>
    let L := (b.flip y).mkContinuous ‖y‖ (fun z => (hb z y).trans_eq (mul_comm _ _))
    have hs := L.hasSum (h.2 x)
    change HasSum (fun n => b (a n) (φ n x • y)) (b (T x) y)
    simp only [map_smul]
    simp only [map_smul] at hs
    exact hs
  | add u v hu hv =>
    simp only [map_add]
    exact hu.add hv

theorem norm_bound {T : X →L[𝕜] Z} {φ : ℕ → X →L[𝕜] 𝕜} {a : ℕ → Z}
    (h : IsNuclearRepresentation T φ a) (u : X ⊗[𝕜] Y) :
    projective (normSeminorm 𝕜 Z) (normSeminorm 𝕜 Y)
      (TensorProduct.map T.toLinearMap LinearMap.id u) ≤
    nuclearCost φ a * injective (normSeminorm 𝕜 X) (normSeminorm 𝕜 Y) u := by
  refine (D03_03.normFormula 𝕜 Z Y _).le.trans ?_
  apply csSup_le
  · exact ⟨_, 0, fun x y => by simp [mul_nonneg (norm_nonneg x) (norm_nonneg y)], rfl⟩
  rintro _ ⟨b,hb,rfl⟩
  refine (expansion h b hb u).norm_le_of_bounded (h.1.hasSum.mul_right _) ?_
  intro n
  refine (hb _ _).trans ((mul_le_mul_of_nonneg_left (contract_le (φ n) u)
    (norm_nonneg (a n))).trans_eq ?_)
  rw [← mul_assoc, mul_comm ‖a n‖]

theorem bound : NuclearTensorBoundSpec.Bound := by
  intro 𝕜 E F _ _ _ _ _ _ _ _ _ H
  dsimp only
  intro p q s hp hq hs hpq T ht φ a h u
  have hT : T = J hpq := J_unique hpq T ht
  subst T
  rw [D03_04.projective_completion p s u, D03_04.injective_completion q s hq hs u]
  have he : TensorProduct.map (J hpq).toLinearMap LinearMap.id
      (TensorProduct.map (j q) (j s) u) = TensorProduct.map (j p) (j s) u := by
    induction u with
    | tmul x y => simp
    | add v w hv hw => simp only [map_add, hv, hw]
  rw [← he]
  exact norm_bound (T := J hpq) (φ := φ) (a := a) h _

end JointAnalysis.AN07.NuclearTensorBound
