import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.GraphSolve
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Unbounded.ClosabilityAndDoubleAdjoint
import Mathlib.Analysis.Normed.Module.HahnBanach

open ExpandedFA.Unbounded
namespace FourVolumes.AN05

variable {𝕜 H K L : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]
  [NormedAddCommGroup L] [InnerProductSpace 𝕜 L] [CompleteSpace L]

/-- A functional controlled by the norm of A factors through A with a
Riesz vector of the same bound, even when the range is not closed. -/
private theorem represent {E : Type*} [AddCommGroup E] [Module 𝕜 E]
    (A : E →ₗ[𝕜] H) (b : E →ₗ[𝕜] 𝕜) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ v, ‖b v‖ ≤ C * ‖A v‖) :
    ∃ u : H, ‖u‖ ≤ C ∧ ∀ v, inner 𝕜 u (A v) = b v := by
  obtain ⟨s, hs⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  have secEq (x : A.range) : A (s x) = (x : H) :=
    congrArg Subtype.val (LinearMap.congr_fun hs x)
  let l := b.comp s
  have hl (x : A.range) : ‖l x‖ ≤ C * ‖x‖ := by
    have h := hb (s x)
    rw [secEq] at h
    exact h
  obtain ⟨g, hg, hn⟩ := exists_extension_norm_eq A.range (l.mkContinuous C hl)
  obtain ⟨u, rfl⟩ := (InnerProductSpace.toDual 𝕜 H).surjective g
  rw [LinearIsometryEquiv.norm_map] at hn
  refine ⟨u, hn.le.trans (l.mkContinuous_norm_le hC hl), fun v => ?_⟩
  refine (hg (A.rangeRestrict v)).trans ?_
  change b (s (A.rangeRestrict v)) = b v
  have h := hb (s (A.rangeRestrict v) - v)
  rw [map_sub, map_sub, secEq, show (A.rangeRestrict v : H) = A v from rfl, sub_self, norm_zero,
    mul_zero, norm_le_zero_iff, sub_eq_zero] at h
  exact h

theorem graphSolve (T : Operator 𝕜 H K) (S : Operator 𝕜 K L)
    (hd : DenselyDefined T) (hc : T.IsClosed) (hs : DenselyDefined S) (hsc : S.IsClosed)
    (hr : range T ≤ kernel S) (f : K) (hf : f ∈ kernel S) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ v : (hilbertAdjoint T).domain, (v : K) ∈ kernel S →
      ‖inner 𝕜 f (v : K)‖ ≤ C * ‖hilbertAdjoint T v‖) :
    ∃ u : T.domain, T u = f ∧ ‖(u : H)‖ ≤ C := by
  have hclosed : _root_.IsClosed (kernel S : Set K) := by
    rw [← orthogonal_range_hilbertAdjoint_eq_kernel S hs hsc]
    exact Submodule.isClosed_orthogonal _
  let : CompleteSpace (kernel S) := hclosed.completeSpace_coe
  have bound (v : (hilbertAdjoint T).domain) :
      ‖inner 𝕜 f (v : K)‖ ≤ C * ‖hilbertAdjoint T v‖ := by
    let p := (kernel S).starProjection (v : K)
    have ho : (v : K) - p ∈ (kernel S).orthogonal :=
      Submodule.sub_starProjection_mem_orthogonal _
    have hz := Submodule.orthogonal_le hr ho
    rw [orthogonal_range_eq_kernel_hilbertAdjoint T hd] at hz
    obtain ⟨hw, he⟩ := (mem_kernel_iff (hilbertAdjoint T) _).mp hz
    let w : (hilbertAdjoint T).domain := ⟨(v : K) - p, hw⟩
    have hp : ((v - w : (hilbertAdjoint T).domain) : K) = p :=
      sub_sub_cancel (v : K) p
    have hi := (Submodule.mem_orthogonal _ _).mp ho f hf
    rw [inner_sub_right, sub_eq_zero] at hi
    have hv := h (v - w) (hp.symm ▸ (kernel S).starProjection_apply_mem (v : K))
    change hilbertAdjoint T w = 0 at he
    rw [hp, ← hi, LinearPMap.map_sub, he, sub_zero] at hv
    exact hv
  obtain ⟨u, hu, he⟩ := represent (hilbertAdjoint T).toFun
    ((InnerProductSpace.toDual 𝕜 K f).toLinearMap.comp (hilbertAdjoint T).domain.subtype)
    C hC bound
  have hg : (u, f) ∈ T.graph.topologicalClosure :=
    (mem_graphClosure_iff_adjoint T hd u f).mpr (fun v => (he v).symm)
  rw [hc.submodule_topologicalClosure_eq] at hg
  obtain ⟨x, hx, hfx⟩ := T.mem_graph_iff.mp hg
  exact ⟨x, hfx, hx ▸ hu⟩

end FourVolumes.AN05
