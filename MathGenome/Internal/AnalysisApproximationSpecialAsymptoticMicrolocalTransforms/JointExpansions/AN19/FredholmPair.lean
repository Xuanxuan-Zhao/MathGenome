import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.FredholmPair
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension

open Filter Topology
open scoped InnerProductSpace QuotientGroup

namespace JointExpansions.AN19

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

omit [CompleteSpace F] in
/-- A left inverse modulo compact operators gives a lower bound when the kernel vanishes. -/
private theorem closed_of_trivial_kernel (A : E →L[𝕜] F) (C : F →L[𝕜] E)
    (h : IsCompactOperator (C.comp A - ContinuousLinearMap.id 𝕜 E))
    (hinj : ∀ x, A x = 0 → x = 0) : IsClosed (Set.range A) := by
  suffices ∃ K, AntilipschitzWith K A by
    obtain ⟨K, hK⟩ := this
    exact hK.isClosed_range A.uniformContinuous
  rw [antilipschitzWith_iff_exists_mul_le_norm]
  by_contra! hn
  obtain ⟨ε, _, hp, ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have small (n : ℕ) : ∃ x, ‖x‖ = 1 ∧ ‖A x‖ < ε n := by
    obtain ⟨x, hx⟩ := hn (ε n) (hp n)
    have hx0 : x ≠ 0 := by intro he; simp [he] at hx
    have hpos := norm_pos_iff.mpr hx0
    refine ⟨(↑(‖x‖⁻¹) : 𝕜) • x, ?_, ?_⟩
    · rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
    · rw [map_smul, norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hpos),
        inv_mul_lt_iff₀ hpos, mul_comm]
      exact hx
  choose x hx hb using small
  have hAx : Tendsto (fun n => A (x n)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => (hb n).le) ht
  let R := C.comp A - ContinuousLinearMap.id 𝕜 E
  obtain ⟨K, hK, hsub⟩ := h.image_closedBall_subset_compact 1
  obtain ⟨y, _, φ, hφ, hy⟩ := hK.tendsto_subseq (x := fun n => R (x n))
    (fun n => hsub ⟨x n, by simp [hx], rfl⟩)
  have hA := hAx.comp hφ.tendsto_atTop
  have hlim : Tendsto (fun n => x (φ n)) atTop (𝓝 (-y)) := by
    simpa [Function.comp_def, R] using ((C.continuous.tendsto 0).comp hA).sub hy
  have hz := hinj (-y) (tendsto_nhds_unique ((A.continuous.tendsto _).comp hlim) hA)
  have hu : ‖-y‖ = 1 := tendsto_nhds_unique hlim.norm (by simp [hx])
  simp [hz] at hu

omit [CompleteSpace E] in
private theorem finite_of_compression (S : Submodule 𝕜 E) [S.HasOrthogonalProjection]
    (T : E →L[𝕜] E) (h : IsCompactOperator (T - ContinuousLinearMap.id 𝕜 E))
    (hz : ∀ x : S, S.orthogonalProjectionOnto (T x) = 0) : FiniteDimensional 𝕜 S := by
  apply FiniteDimensional.of_isCompactOperator_id
  convert ((h.comp_clm S.subtypeL).clm_comp S.orthogonalProjectionOnto).neg using 1
  funext x
  simp [hz, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]

/-- Two-sided invertibility modulo compact operators implies the Fredholm property. -/
theorem fredholmPair (P : E →L[𝕜] F) (B : F →L[𝕜] E)
    (hl : IsCompactOperator (B.comp P - ContinuousLinearMap.id 𝕜 E))
    (hr : IsCompactOperator (P.comp B - ContinuousLinearMap.id 𝕜 F)) :
    IsClosed (Set.range P) ∧ FiniteDimensional 𝕜 P.ker ∧
      FiniteDimensional 𝕜 (F ⧸ P.range) := by
  let S := P.kerᗮ
  let A := P.comp S.subtypeL
  let C := S.orthogonalProjectionOnto.comp B
  have hcompact : IsCompactOperator (C.comp A - ContinuousLinearMap.id 𝕜 S) := by
    convert (hl.comp_clm S.subtypeL).clm_comp S.orthogonalProjectionOnto using 1
    funext x
    simp [A, C, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  have hclosed : IsClosed (Set.range A) := by
    apply closed_of_trivial_kernel A C hcompact
    intro x hx
    exact Subtype.ext (Submodule.disjoint_def.mp P.ker.isCompl_orthogonal.disjoint
      x.val hx x.property)
  have heq : Set.range A = Set.range P := by
    refine Set.Subset.antisymm (by rintro _ ⟨x, rfl⟩; exact ⟨x.val, rfl⟩) ?_
    rintro _ ⟨x, rfl⟩
    obtain ⟨y, hy, z, hz, rfl⟩ := P.ker.exists_add_mem_mem_orthogonal x
    change P y = 0 at hy
    exact ⟨⟨z, hz⟩, by rw [map_add, hy, zero_add]; rfl⟩
  rw [heq] at hclosed
  refine ⟨hclosed, finite_of_compression P.ker (B.comp P) hl ?_, ?_⟩
  · intro x
    have hx : P x = 0 := x.property
    simp [hx]
  · have : CompleteSpace P.range := hclosed.isComplete.completeSpace_coe
    have : FiniteDimensional 𝕜 P.rangeᗮ :=
      finite_of_compression P.rangeᗮ (P.comp B) hr fun x =>
        Submodule.orthogonalProjectionOnto_orthogonal_apply_eq_zero
          (show P (B x) ∈ P.range from ⟨B x, rfl⟩)
    exact (P.range.quotientEquivOfIsCompl _ P.range.isCompl_orthogonal).symm.finiteDimensional

end JointExpansions.AN19
