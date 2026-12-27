import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.HSCompose
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.NuclearMap
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.TraceIdeals.HilbertSchmidtBasis

namespace JointAnalysis.AN07.HSCompose
open ExpandedFA.TraceIdeals HilbertSchmidtDefinitions HilbertSchmidtBasis
open scoped InnerProductSpace
open ExpandedFA.Hilbert.OrthonormalExpansion
open ContinuousLinearMap

private lemma padSum {I X Y Z : Type*} [Zero X] [Zero Y] [AddCommMonoid Z]
    [TopologicalSpace Z] (p : I → X) (q : I → Y) (s : Set I)
    (j : s → ℕ) (hj : Function.Injective j) (f : X → Y → Z) (hf : f 0 0 = 0)
    (hs : Function.support (fun i => f (p i) (q i)) ⊆ s)
    {z : Z} (h : HasSum (fun i => f (p i) (q i)) z) :
    HasSum (fun n => f (Function.extend j (fun i => p i.val) 0 n)
      (Function.extend j (fun i => q i.val) 0 n)) z := by
  apply (hj.hasSum_iff ?_).mp
  · simpa only [Function.comp_def, hj.extend_apply] using
      (hasSum_subtype_iff_of_support_subset hs).mpr h
  · intro n hn
    rw [Function.extend_apply' _ _ _ hn, Function.extend_apply' _ _ _ hn]
    exact hf

variable {𝕜 H G I : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [CompleteSpace H] [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [CompleteSpace G]

omit [CompleteSpace H] [CompleteSpace G] in
private lemma finiteBound (B : H →L[𝕜] G) (b : ℝ)
    (h : ∀ (n : ℕ) (e : Fin n → H), Orthonormal 𝕜 e → ∑ i, ‖B (e i)‖ ^ 2 ≤ b ^ 2)
    (e : I → H) (he : Orthonormal 𝕜 e) (s : Finset I) :
    ∑ i ∈ s, ‖B (e i)‖ ^ 2 ≤ b ^ 2 := by
  let t := (Fintype.equivFin s).symm
  have ht := h _ _ ((he.comp (Subtype.val : s → I) Subtype.val_injective).comp t t.injective)
  rw [← Finset.sum_attach s (fun i => ‖B (e i)‖ ^ 2)]
  exact (Fintype.sum_equiv t.symm _ _ (by intro i; simp [Function.comp])).le.trans ht

private lemma adjointBound (B : H →L[𝕜] G) (b : ℝ)
    (h : ∀ (n : ℕ) (e : Fin n → H), Orthonormal 𝕜 e → ∑ i, ‖B (e i)‖ ^ 2 ≤ b ^ 2)
    (e : I → G) (he : HilbertSchmidtDefinitions.Spec.IsBasis (𝕜 := 𝕜) e) (s : Finset I) :
    ∑ i ∈ s, ‖adjoint B (e i)‖ ^ 2 ≤ b ^ 2 := by
  obtain ⟨J, w, hw⟩ := exists_maximal_orthonormal_family 𝕜 H
  apply (ENNReal.ofReal_le_ofReal_iff (sq_nonneg b)).mp
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  refine (ENNReal.sum_le_tsum s).trans ?_
  change basisSquareSum (adjoint B) e ≤ _
  rw [← square_in_basis _ e he, adjoint_square, square_in_basis _ w hw]
  change (∑' k, ENNReal.ofReal (‖B (w k)‖ ^ 2)) ≤ _
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun u => ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (finiteBound B b h w hw.1 u)

theorem nuclearComposition : Spec.NuclearComposition := by
  intro 𝕜 _ H _ _ _ G _ _ _ F _ _ _ B A a b ha hb hB hA
  obtain ⟨I, e, he⟩ := exists_maximal_orthonormal_family 𝕜 G
  let p : I → H →L[𝕜] 𝕜 := fun i => InnerProductSpace.toDual 𝕜 H (adjoint B (e i))
  let q : I → F := fun i => A (e i)
  let c : I → ℝ := fun i => ‖p i‖ * ‖q i‖
  have bound : ∀ s : Finset I, ∑ i ∈ s, c i ≤ a * b := by
    intro s
    refine (Real.sum_mul_le_sqrt_mul_sqrt s (fun i => ‖p i‖) (fun i => ‖q i‖)).trans ?_
    rw [mul_comm a b]
    apply mul_le_mul _ _ (Real.sqrt_nonneg _) hb
    · simp only [p, LinearIsometryEquiv.norm_map]
      exact (Real.sqrt_le_sqrt (adjointBound B b hB e he s)).trans_eq (Real.sqrt_sq hb)
    · exact (Real.sqrt_le_sqrt (finiteBound A a hA e he.1 s)).trans_eq (Real.sqrt_sq ha)
  have hc : Summable c := summable_of_sum_le (fun i => mul_nonneg (norm_nonneg _)
    (norm_nonneg _)) bound
  let s := Function.support c
  have : Countable s := hc.countable_support
  obtain ⟨j, hj⟩ := Countable.exists_injective_nat s
  have cost := padSum p q s j hj (fun u v => ‖u‖ * ‖v‖) (by simp)
    (Set.Subset.rfl) hc.hasSum
  refine ⟨Function.extend j (fun i => p i.val) 0, Function.extend j (fun i => q i.val) 0,
    ⟨cost.summable, ?_⟩, cost.tsum_eq.le.trans (hc.tsum_le_of_sum_le bound)⟩
  intro x
  apply padSum p q s j hj (fun u v => u x • v) (by simp)
  · intro i hi
    change p i x • q i ≠ 0 at hi
    change ‖p i‖ * ‖q i‖ ≠ 0
    intro hz
    rcases mul_eq_zero.mp hz with h | h
    · exact hi (by simp [norm_eq_zero.mp h])
    · exact hi (by simp [norm_eq_zero.mp h])
  · have hex : HasSum (fun i => ⟪e i, B x⟫_𝕜 • e i) (B x) :=
      finiteSubsetNet_expansion 𝕜 G I e he (B x)
    simpa only [p, q, InnerProductSpace.toDual_apply_apply, adjoint_inner_left,
      comp_apply, map_smul] using A.hasSum hex

end JointAnalysis.AN07.HSCompose
