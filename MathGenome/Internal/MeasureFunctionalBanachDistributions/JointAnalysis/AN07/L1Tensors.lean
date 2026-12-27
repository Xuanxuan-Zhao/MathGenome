import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.L1Tensors
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.TensorEstimates

open scoped TensorProduct lp
noncomputable section
namespace JointAnalysis.AN07.L1Tensors
open TensorEstimatesSpec TensorEstimates D03_01

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
  {n : ℕ} (k : Fin n ↪ ℕ)

private abbrev unitVec (𝕜 : Type*) [RCLike 𝕜] (i : ℕ) : ℓ¹(ℕ, 𝕜) :=
  lp.single 1 i (1 : 𝕜)

private lemma partial_norm (b : ℓ¹(ℕ, 𝕜)) :
    ∑ j, ‖b (k j)‖ ≤ ‖b‖ := by
  simpa [Finset.sum_map] using lp.sum_rpow_le_norm_rpow (by simp) b (Finset.univ.map k)

private lemma extract (x : Fin n → E) (j : Fin n) :
    ∑ i, unitVec 𝕜 (k i) (k j) • x i = x j := by
  rw [Finset.sum_eq_single j]
  · rw [unitVec, lp.single_apply_self, one_smul]
  · intro i _ hi
    rw [unitVec, lp.single_apply_ne _ _ _ (k.injective.ne hi.symm), zero_smul]
  · simp

private lemma cost_lower (p : Seminorm 𝕜 E) (x : Fin n → E)
    {r : ℝ} (hr : r ∈ costs p (normSeminorm 𝕜 ℓ¹(ℕ, 𝕜))
      (∑ j, x j ⊗ₜ[𝕜] unitVec 𝕜 (k j))) : ∑ j, p (x j) ≤ r := by
  obtain ⟨m, a, b, hab, rfl⟩ := hr
  have step (j : Fin n) : p (x j) ≤ ∑ i, ‖b i (k j)‖ * p (a i) := by
    let L := TensorProduct.lift (((LinearMap.lsmul 𝕜 E).comp
      (lp.evalₗ (fun _ : ℕ => 𝕜) 1 (k j))).flip)
    have h := congrArg L hab
    rw [map_sum, map_sum] at h
    change ∑ i, b i (k j) • a i = ∑ i, unitVec 𝕜 (k i) (k j) • x i at h
    rw [extract k x j] at h
    rw [← h]
    suffices ∀ s : Finset (Fin m), p (∑ i ∈ s, b i (k j) • a i) ≤
        ∑ i ∈ s, ‖b i (k j)‖ * p (a i) from this _
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact (map_add_le_add p _ _).trans (add_le_add (map_smul_eq_mul p _ _).le ih)
  refine (Finset.sum_le_sum (fun j _ => step j)).trans ?_
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro i _
  rw [← Finset.sum_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (partial_norm k (b i)) (by simp)

private lemma norm_vector (z : Fin n → 𝕜) :
    ‖∑ i, z i • unitVec 𝕜 (k i)‖ = ∑ i, ‖z i‖ := by
  refine le_antisymm ((norm_sum_le _ _).trans ?_) ?_
  · simp [norm_smul]
  · refine le_trans ?_ (partial_norm k _)
    apply Finset.sum_le_sum
    intro j _
    have h : (∑ i, z i • unitVec 𝕜 (k i)) (k j) = z j := by
      simp only [lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
      simpa only [smul_eq_mul, mul_comm] using extract (𝕜 := 𝕜) k z j
    rw [h]

theorem formulas : L1TensorsSpec.formulas := by
  intro 𝕜 E _ _ _ _ p n x k
  let q := normSeminorm 𝕜 ℓ¹(ℕ, 𝕜)
  let u := ∑ j, x j ⊗ₜ[𝕜] unitVec 𝕜 (k j)
  let S := {r : ℝ | ∃ φ ∈ dualDisk p, (∑ j, ‖φ (x j)‖) = r}
  change projective p q u = _ ∧ injective p q u = sSup S
  constructor
  · refine le_antisymm (projective_le_cost p q ⟨n, x, fun j => unitVec 𝕜 (k j), rfl, ?_⟩)
      (le_csInf (costBounds p q u).1 fun _ hr => cost_lower k p x hr)
    simp [q]
  have hb : BddAbove S := by
    refine ⟨∑ j, p (x j), ?_⟩
    rintro _ ⟨φ, hφ, rfl⟩
    exact Finset.sum_le_sum fun j _ => hφ (x j)
  have ev (φ : E →L[𝕜] 𝕜) (ψ : ℓ¹(ℕ, 𝕜) →L[𝕜] 𝕜) :
      productEval φ ψ u = ψ (∑ i, φ (x i) • unitVec 𝕜 (k i)) := by
    simp [u, smul_eq_mul]
  refine le_antisymm (csSup_le (s := tests p q u) ⟨0, (testBounds p q u).1⟩ ?_)
    (csSup_le (s := S) ⟨_, 0, fun y => by simp, rfl⟩ ?_)
  · rintro _ ⟨φ, hφ, ψ, hψ, rfl⟩
    change ‖productEval φ ψ u‖ ≤ _
    rw [ev]
    refine (hψ _).trans ?_
    change ‖∑ i, φ (x i) • unitVec 𝕜 (k i)‖ ≤ _
    rw [norm_vector k (fun i => φ (x i))]
    exact le_csSup hb ⟨φ, hφ, rfl⟩
  · rintro _ ⟨φ, hφ, rfl⟩
    let v := ∑ i, φ (x i) • unitVec 𝕜 (k i)
    obtain ⟨ψ, he, hψ⟩ := C04_01.normingTest 𝕜 _ q continuous_norm v
    refine le_trans ?_ (eval_le_injective p q hφ (ψ := ψ) hψ u)
    rw [ev, he, RCLike.norm_ofReal, abs_of_nonneg (show 0 ≤ q v by simp)]
    exact (norm_vector k (fun i => φ (x i))).symm.le

end JointAnalysis.AN07.L1Tensors
