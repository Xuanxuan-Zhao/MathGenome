import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Inclusions

open Set MeasureTheory

noncomputable section
namespace FourVolumes.EQ02.Inclusions

abbrev CompactValuesOn := @FourVolumes.EQ02.CompactValuesOn
abbrev ConvexValuesOn := @FourVolumes.EQ02.ConvexValuesOn
abbrev InclusionUSCOn := @FourVolumes.EQ02.InclusionUSCOn
abbrev InclusionPath := @FourVolumes.EQ02.InclusionPath
abbrev InclusionPathsFrom := @FourVolumes.EQ02.InclusionPathsFrom
abbrev InclusionReachable := @FourVolumes.EQ02.InclusionReachable
abbrev InclusionPathsUSCOn := @FourVolumes.EQ02.InclusionPathsUSCOn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : Set E} {F : E → Set E} {ξ : E}

theorem inclusionPath_singleton (x : ℝ → E) (a : ℝ) (ha : x a ∈ K) :
    InclusionPath K F {a} x := by
  refine ⟨inferInstance, singleton_nonempty _, ?_, ?_, ?_⟩
  · simpa [MapsTo] using ha
  · intro b c h
    have hb : b = a := h left_mem_uIcc
    have hc : c = a := h right_mem_uIcc
    rw [hb, hc]
  · simp

theorem inclusionReachable_zero (hξ : ξ ∈ K) :
    InclusionReachable K F 0 le_rfl ξ = {ξ} := by
  ext z
  constructor
  · rintro ⟨p, ⟨x, _, hx, hp⟩, rfl⟩
    exact (hp _).trans hx.2
  · intro hz
    have he : z = ξ := hz
    subst z
    refine ⟨ContinuousMap.const _ ξ, ⟨fun _ => ξ, ?_, ⟨⟨le_rfl, le_rfl⟩, rfl⟩, fun _ => rfl⟩, rfl⟩
    rw [Icc_self]
    exact inclusionPath_singleton _ _ hξ

end FourVolumes.EQ02.Inclusions
