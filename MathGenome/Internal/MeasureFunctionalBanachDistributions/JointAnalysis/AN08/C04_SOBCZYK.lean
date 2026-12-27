import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.C04_SOBCZYK
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.P1.C01SequenceSpaces
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Supplements.Sobczyk

open ExpandedFA.P1.C01SequenceSpaces ExpandedFA.Supplements.Sobczyk
namespace JointAnalysis.AN08.Sobczyk
universe u v

/-- The two models of null sequences agree coordinate by coordinate. -/
theorem coordinateEquivalence (𝕜 : Type u) [RCLike 𝕜] :
    ∃ e : SequenceC0 𝕜 ≃ₗᵢ[𝕜] C0 𝕜, ∀ x n, e x n = x.val n := by
  obtain ⟨hseq, _⟩ := c0_identification 𝕜
  obtain ⟨hmap, hsup⟩ := c0_sequence_identification 𝕜
  have hex : ∀ x : SequenceC0 𝕜, ∃ y : C0 𝕜, (y : ℕ → 𝕜) = fun n => x.val n :=
    fun x => (hmap _).mpr x.property
  choose f hf using hex
  have h (x : SequenceC0 𝕜) (n : ℕ) : f x n = x.val n := congrFun (hf x) n
  let L : SequenceC0 𝕜 →ₗᵢ[𝕜] C0 𝕜 :=
    { toFun := f
      map_add' := by
        intro x y
        apply ZeroAtInftyContinuousMap.ext
        intro n
        change f (x + y) n = f x n + f y n
        rw [h, h, h]
        rfl
      map_smul' := by
        intro a x
        apply ZeroAtInftyContinuousMap.ext
        intro n
        change f (a • x) n = a • f x n
        rw [h, h]
        rfl
      norm_map' := by
        intro x
        have hx := hsup (f x)
        simp only [h] at hx
        exact hx.unique (lp.isLUB_norm x.val) }
  have onto : Function.Surjective L := by
    intro y
    obtain ⟨x, hx⟩ := (hseq y).mpr ((hmap y).mp ⟨y, rfl⟩)
    exact ⟨x, ZeroAtInftyContinuousMap.ext fun n => (h x n).trans (congrFun hx n)⟩
  exact ⟨LinearIsometryEquiv.ofSurjective L onto, h⟩

theorem extension : Spec.Extension.{u,v} := by
  intro 𝕜 X _ _ _ _ Y _hY T
  obtain ⟨e, _⟩ := coordinateEquivalence 𝕜
  let U := e.toContinuousLinearEquiv.toContinuousLinearMap.comp T
  have hU : ‖U‖ ≤ ‖T‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T)
    intro y
    change ‖e (T y)‖ ≤ _
    rw [e.norm_map]
    exact T.le_opNorm y
  obtain ⟨V, hV, hN⟩ := sobczyk_extension 𝕜 X Y U
  refine ⟨e.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp V, ?_, ?_⟩
  · intro y
    change e.symm (V (y : X)) = T y
    rw [hV]
    exact e.symm_apply_apply (T y)
  · apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro x
    change ‖e.symm (V x)‖ ≤ _
    rw [e.symm.norm_map]
    exact (V.le_opNorm x).trans (mul_le_mul_of_nonneg_right
      (hN.trans (mul_le_mul_of_nonneg_left hU (by norm_num))) (norm_nonneg x))

theorem projection : Spec.Projection.{u,v} := by
  intro 𝕜 X _ _ _ _ Y hY J
  obtain ⟨S, hS, hN⟩ := extension 𝕜 X Y hY J.symm.toContinuousLinearMap
  refine ⟨J.toContinuousLinearMap.comp S, ?_, ?_⟩
  · intro y
    change J (S (y : X)) = y
    rw [hS]
    exact J.apply_symm_apply y
  · rw [mul_assoc, mul_left_comm]
    exact (J.toContinuousLinearMap.opNorm_comp_le S).trans
      (mul_le_mul_of_nonneg_left hN (norm_nonneg _))

end JointAnalysis.AN08.Sobczyk
