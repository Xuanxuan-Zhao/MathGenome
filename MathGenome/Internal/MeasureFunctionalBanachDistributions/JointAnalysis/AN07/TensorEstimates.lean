import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.TensorEstimates
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.D03_01
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.C04_01

open scoped TensorProduct
noncomputable section
namespace JointAnalysis.AN07.TensorEstimates
open D03_01 TensorEstimatesSpec

variable {𝕜 E F : Type*} [RCLike 𝕜] [AddCommGroup E] [AddCommGroup F]
  [Module 𝕜 E] [Module 𝕜 F]
  (p : Seminorm 𝕜 E) (q : Seminorm 𝕜 F)

theorem single_cost (x : E) (y : F) : p x * q y ∈ costs p q (x ⊗ₜ[𝕜] y) :=
  ⟨1, fun _ => x, fun _ => y, by simp, by simp⟩

theorem add_cost {u v : E ⊗[𝕜] F} {a b : ℝ}
    (ha : a ∈ costs p q u) (hb : b ∈ costs p q v) : a + b ∈ costs p q (u + v) := by
  obtain ⟨m, x, y, rfl, rfl⟩ := ha
  obtain ⟨n, z, w, rfl, rfl⟩ := hb
  refine ⟨m + n, Fin.addCases x z, Fin.addCases y w, ?_, ?_⟩ <;> simp [Fin.sum_univ_add]

theorem cost_nonneg {u : E ⊗[𝕜] F} {a : ℝ} (ha : a ∈ costs p q u) : 0 ≤ a := by
  obtain ⟨n, x, y, _, rfl⟩ := ha
  exact Finset.sum_nonneg fun i _ => mul_nonneg (by simp) (by simp)

theorem costBounds : TensorEstimatesSpec.costBounds := by
  intro 𝕜 E F _ _ _ _ _ p q u
  refine ⟨?_, 0, fun _ h => cost_nonneg p q h⟩
  induction u with
  | tmul x y => exact ⟨_, single_cost p q x y⟩
  | add u v hu hv =>
    obtain ⟨a, ha⟩ := hu
    obtain ⟨b, hb⟩ := hv
    exact ⟨_, add_cost p q ha hb⟩

theorem projective_le_cost {u : E ⊗[𝕜] F} {a : ℝ} (ha : a ∈ costs p q u) :
    projective p q u ≤ a := csInf_le (costBounds p q u).2 ha

theorem projectiveSeminorm : TensorEstimatesSpec.projectiveSeminorm := by
  intro 𝕜 E F _ _ _ _ _ p q
  have hz : projective p q 0 = 0 := by
    apply le_antisymm
    · exact projective_le_cost p q ⟨0, fun _ => 0, fun _ => 0, by simp, by simp⟩
    · exact le_csInf (costBounds p q 0).1 fun _ h => cost_nonneg p q h
  refine ⟨Seminorm.ofSMulLE (𝕜 := 𝕜) (projective p q) hz ?_ ?_, fun _ => rfl⟩
  · intro u v
    refine sub_le_iff_le_add.mp (le_csInf (costBounds p q u).1 ?_)
    intro a ha
    rw [sub_le_iff_le_add, add_comm a]
    exact sub_le_iff_le_add.mp (le_csInf (costBounds p q v).1
      fun b hb => sub_le_iff_le_add.mpr (by rw [add_comm b]; exact projective_le_cost p q (add_cost p q ha hb)))
  · intro c u
    by_cases hc : c = 0
    · simp [hc, hz]
    rw [mul_comm]
    refine (div_le_iff₀ (norm_pos_iff.mpr hc)).mp (le_csInf (costBounds p q u).1 ?_)
    rintro _ ⟨n, x, y, rfl, rfl⟩
    rw [div_le_iff₀ (norm_pos_iff.mpr hc), mul_comm]
    apply projective_le_cost
    refine ⟨n, fun i => c • x i, y, ?_, ?_⟩
    · simp [Finset.smul_sum, TensorProduct.smul_tmul']
    · simp [map_smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem projectiveMono : TensorEstimatesSpec.projectiveMono := by
  intro 𝕜 E F _ _ _ _ _ p q p' q' hp hq u
  refine le_csInf (costBounds p' q' u).1 ?_
  rintro _ ⟨n, x, y, rfl, rfl⟩
  refine (projective_le_cost p q ⟨n, x, y, rfl, rfl⟩).trans ?_
  exact Finset.sum_le_sum fun i _ => mul_le_mul (hp _) (hq _) (by simp) (by simp)

variable [TopologicalSpace E] [TopologicalSpace F]

theorem testBounds : TensorEstimatesSpec.testBounds := by
  intro 𝕜 E F _ _ _ _ _ _ _ p q u
  constructor
  · refine ⟨0, fun x => by simp, 0, fun y => by simp, ?_⟩
    change ‖productEval (0 : E →L[𝕜] 𝕜) (0 : F →L[𝕜] 𝕜) u‖ = 0
    rw [norm_eq_zero]
    induction u with
    | tmul x y => simp
    | add u v hu hv => rw [map_add, hu, hv, add_zero]
  · rintro _ ⟨φ, hφ, ψ, hψ, rfl⟩ _ ⟨n, x, y, rfl, rfl⟩
    change ‖productEval φ ψ (∑ i, x i ⊗ₜ[𝕜] y i)‖ ≤ _
    rw [map_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [productEval_tmul, norm_mul]
    exact mul_le_mul (hφ _) (hψ _) (norm_nonneg _) (by simp)

theorem test_le_projective {u : E ⊗[𝕜] F} {a : ℝ} (ha : a ∈ tests p q u) :
    a ≤ projective p q u :=
  le_csInf (costBounds p q u).1 ((testBounds p q u).2 a ha)

theorem injective_le_projective : TensorEstimatesSpec.injective_le_projective := by
  intro 𝕜 E F _ _ _ _ _ _ _ p q u
  exact csSup_le ⟨0, (testBounds p q u).1⟩ fun _ h => test_le_projective p q h

theorem test_le_injective {u : E ⊗[𝕜] F} {a : ℝ} (ha : a ∈ tests p q u) :
    a ≤ injective p q u :=
  le_csSup (s := tests p q u) ⟨projective p q u, fun _ h => test_le_projective p q h⟩ ha

theorem eval_le_injective {φ : E →L[𝕜] 𝕜} {ψ : F →L[𝕜] 𝕜}
    (hφ : φ ∈ dualDisk p) (hψ : ψ ∈ dualDisk q) (u : E ⊗[𝕜] F) :
    ‖productEval φ ψ u‖ ≤ injective p q u :=
  test_le_injective p q ⟨φ, hφ, ψ, hψ, rfl⟩

theorem injectiveMono : TensorEstimatesSpec.injectiveMono := by
  intro 𝕜 E F _ _ _ _ _ _ _ p q p' q' hp hq u
  refine csSup_le (s := tests p q u) ⟨0, (testBounds p q u).1⟩ ?_
  rintro _ ⟨φ, hφ, ψ, hψ, rfl⟩
  exact eval_le_injective p' q' (φ := φ) (ψ := ψ)
    (fun x => (hφ x).trans (hp x)) (fun y => (hψ y).trans (hq y)) u

theorem injectiveSeminorm : TensorEstimatesSpec.injectiveSeminorm := by
  intro 𝕜 E F _ _ _ _ _ _ _ p q
  have ne (u : E ⊗[𝕜] F) : (tests p q u).Nonempty := ⟨0, (testBounds p q u).1⟩
  refine ⟨Seminorm.ofSMulLE (𝕜 := 𝕜) (injective p q) ?_ ?_ ?_, fun _ => rfl⟩
  · refine le_antisymm (csSup_le (ne 0) ?_) (test_le_injective p q (testBounds p q 0).1)
    rintro _ ⟨φ, _, ψ, _, rfl⟩
    simp
  · intro u v
    refine csSup_le (ne _) ?_
    rintro _ ⟨φ, hφ, ψ, hψ, rfl⟩
    rw [map_add]
    exact (norm_add_le _ _).trans (add_le_add
      (eval_le_injective p q hφ hψ u) (eval_le_injective p q hφ hψ v))
  · intro c u
    refine csSup_le (ne _) ?_
    rintro _ ⟨φ, hφ, ψ, hψ, rfl⟩
    rw [map_smul, smul_eq_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left (eval_le_injective p q hφ hψ u) (norm_nonneg _)

theorem cross : TensorEstimatesSpec.cross := by
  intro 𝕜 E F _ _ _ _ _ _ _ _ _ p q hp hq x y
  obtain ⟨φ, hx, hφ⟩ := C04_01.normingTest 𝕜 E p hp x
  obtain ⟨ψ, hy, hψ⟩ := C04_01.normingTest 𝕜 F q hq y
  have lo := eval_le_injective p q (φ := φ) (ψ := ψ) hφ hψ (x ⊗ₜ[𝕜] y)
  rw [productEval_tmul, hx, hy, norm_mul, RCLike.norm_ofReal, RCLike.norm_ofReal,
    abs_of_nonneg (show 0 ≤ p x by simp), abs_of_nonneg (show 0 ≤ q y by simp)] at lo
  have mid := injective_le_projective p q (x ⊗ₜ[𝕜] y)
  have hi := projective_le_cost p q (single_cost p q x y)
  exact ⟨le_antisymm (mid.trans hi) lo, le_antisymm hi (lo.trans mid)⟩

end JointAnalysis.AN07.TensorEstimates
