import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.PiQuotientNorm
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.QuotientSeminorm
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.TensorEstimates
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.TensorKernel

open scoped TensorProduct Topology
open Filter
namespace JointAnalysis.AN07.PiQuotientNorm
open D03_01 QuotientSeminorm TensorEstimates

variable {𝕜 E F : Type*} [RCLike 𝕜] [AddCommGroup E] [AddCommGroup F]
  [Module 𝕜 E] [Module 𝕜 F]
  (M : Submodule 𝕜 E) (N : Submodule 𝕜 F) (p : Seminorm 𝕜 E) (q : Seminorm 𝕜 F)

private theorem contract (x : E) : quotient M p (M.mkQ x) ≤ p x := by
  let := p.toAddGroupSeminorm.toSeminormedAddCommGroup
  exact Submodule.Quotient.norm_mk_le M x

private theorem lift_lt (x : E ⧸ M) {d : ℝ} (hd : 0 < d) :
    ∃ a, M.mkQ a = x ∧ p a < quotient M p x + d := by
  have h : x ∈ M.mkQ '' {a | p a < quotient M p x + d} := by
    rw [imageBall]
    exact lt_add_of_pos_right _ hd
  obtain ⟨a, ha, hx⟩ := h
  exact ⟨a, hx, ha⟩

theorem map_le (u : E ⊗[𝕜] F) :
    projective (quotient M p) (quotient N q) (TensorProduct.map M.mkQ N.mkQ u) ≤
      projective p q u := by
  refine le_csInf (costBounds p q u).1 ?_
  rintro _ ⟨n, x, y, rfl, rfl⟩
  refine (projective_le_cost _ _ ⟨n, fun i => M.mkQ (x i), fun i => N.mkQ (y i),
    by simp [map_sum], rfl⟩).trans ?_
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul (contract M p _) (contract N q _) (by simp) (by simp)

/-- Any lower bound on the fiber is bounded by every quotient cost. -/
private theorem lower_le_cost {n : ℕ} (x : Fin n → E ⧸ M) (y : Fin n → F ⧸ N)
    (b : ℝ) (hb : ∀ u, TensorProduct.map M.mkQ N.mkQ u =
      ∑ i, x i ⊗ₜ[𝕜] y i → b ≤ projective p q u) :
    b ≤ ∑ i, quotient M p (x i) * quotient N q (y i) := by
  let f := fun d : ℝ => ∑ i, (quotient M p (x i) + d) * (quotient N q (y i) + d)
  have hc : Continuous f := continuous_finsetSum _ fun i _ =>
    (continuous_const.add continuous_id').mul (continuous_const.add continuous_id')
  suffices b ≤ f 0 by simpa [f] using this
  apply ge_of_tendsto (hc.continuousAt.continuousWithinAt :
    Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (f 0)))
  filter_upwards [self_mem_nhdsWithin] with d hd
  have hd' : 0 < d := hd
  choose a ha hpa using fun i => lift_lt M p (x i) hd'
  choose c hc' hqc using fun i => lift_lt N q (y i) hd'
  refine (hb (∑ i, a i ⊗ₜ[𝕜] c i) (by simp [map_sum, ha, hc'])).trans ?_
  refine (projective_le_cost p q ⟨n, a, c, rfl, rfl⟩).trans ?_
  exact Finset.sum_le_sum fun i _ => mul_le_mul (hpa i).le (hqc i).le
    (by simp) (le_trans (by simp : 0 ≤ p (a i)) (hpa i).le)

theorem formula (v : (E ⧸ M) ⊗[𝕜] (F ⧸ N)) :
    projective (quotient M p) (quotient N q) v =
      sInf (projective p q '' {u | TensorProduct.map M.mkQ N.mkQ u = v}) := by
  let S := projective p q '' {u | TensorProduct.map M.mkQ N.mkQ u = v}
  have lower : projective (quotient M p) (quotient N q) v ∈ lowerBounds S := by
    rintro _ ⟨u, hu, rfl⟩
    change TensorProduct.map M.mkQ N.mkQ u = v at hu
    rw [← hu]
    exact map_le M N p q u
  refine le_antisymm (le_csInf ?_ lower) (le_csInf (costBounds _ _ v).1 ?_)
  · obtain ⟨u, hu⟩ := (tensorQuotient_surjective_ker M N).1 v
    exact ⟨_, u, hu, rfl⟩
  · have h : ∀ u, TensorProduct.map M.mkQ N.mkQ u = v → sInf S ≤ projective p q u :=
      fun u hu => csInf_le (show BddBelow S from ⟨_, lower⟩) ⟨u, hu, rfl⟩
    rintro _ ⟨n, x, y, hv, rfl⟩
    exact lower_le_cost M N p q x y _ fun u hu => h u (hu.trans hv)

theorem quotient_norm {K X : Type*} [RCLike K] [NormedAddCommGroup X]
    [NormedSpace K X] (L : Submodule K X) :
    quotient L (normSeminorm K X) = normSeminorm K (X ⧸ L) := by
  ext z
  obtain ⟨x, rfl⟩ := L.mkQ_surjective z
  rw [representative]
  exact (quotient_norm_mk_eq L.toAddSubgroup x).symm

theorem normFormula : PiQuotientNormSpec.normFormula := by
  intro 𝕜 E F _ _ _ _ _ M N v
  rw [← quotient_norm M, ← quotient_norm N]
  exact formula M N (normSeminorm 𝕜 E) (normSeminorm 𝕜 F) v

end JointAnalysis.AN07.PiQuotientNorm
