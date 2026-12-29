import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.C01_HILBERT
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.Orthonormal

open scoped InnerProductSpace

namespace JointExpansions.AN13
universe u v w

theorem finiteProjection :
  ∀ (𝕜 : Type u) (H : Type v) [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] {ι : Type w} (e : ι → H),
    Orthonormal 𝕜 e → ∀ (s : Finset ι) (f : H),
      let V := Submodule.span 𝕜 (e '' (s : Set ι))
      let p := ∑ i ∈ s, ⟪e i, f⟫_𝕜 • e i
      IsBest f (V : Set H) p ∧ (∀ q, IsBest f (V : Set H) q → q = p) ∧
        ‖f - p‖ ^ 2 = ‖f‖ ^ 2 - ∑ i ∈ s, ‖⟪e i, f⟫_𝕜‖ ^ 2 := by

  intro 𝕜 H _ _ _ _ ι e he s f V p
  let c := fun i => ⟪e i, f⟫_𝕜
  have hV : FiniteDimensional 𝕜 V :=
    Module.Finite.span_of_finite 𝕜 (s.finite_toSet.image e)
  have hp : p ∈ V := by
    exact V.sum_mem fun i hi =>
      V.smul_mem _ (Submodule.subset_span ⟨i, hi, rfl⟩)
  have horth : V ≤ LinearMap.ker (innerSL 𝕜 (f - p)).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    change ⟪f - p, e i⟫_𝕜 = 0
    rw [inner_eq_zero_symm, inner_sub_right]
    exact sub_eq_zero.mpr (he.inner_right_sum c hi).symm
  obtain ⟨hu, hproj⟩ := hilbertSubspaceProjection 𝕜 H V V.closed_of_finiteDimensional f
  have hb := (hproj p).1.mpr ⟨hp, fun _ hw => horth hw⟩
  refine ⟨hb, fun _ hq => hu.unique hq hb, ?_⟩
  have hn : ‖p‖ ^ 2 = ∑ i ∈ s, ‖c i‖ ^ 2 := by
    rw [@InnerProductSpace.norm_sq_eq_re_inner 𝕜 H]
    unfold p
    rw [he.inner_sum c c s, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [RCLike.conj_mul]
    norm_cast
  have hzero := (hproj p).2 hb 0 V.zero_mem
  rw [sub_zero, sub_zero, hn] at hzero
  exact eq_sub_iff_add_eq.mpr hzero.symm

end JointExpansions.AN13
