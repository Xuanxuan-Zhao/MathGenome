import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN01.C03_04
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN01.C03_05
import Mathlib.Topology.Order.DenselyOrdered

open Set Filter Topology

namespace FourVolumes.AN01

/-- AN-01, Corollary 1.22. Both limits are relative to the open interval. -/
theorem uniformContinuousIooIffEndpointLimits {a b : ℝ} {𝕜 : Type} [RCLike 𝕜]
    {f : Ioo a b → 𝕜} (hab : a < b) (hf : Continuous f) :
    UniformContinuous f ↔
      (∃ L, Tendsto f (comap Subtype.val (𝓝 a)) (𝓝 L)) ∧
      (∃ R, Tendsto f (comap Subtype.val (𝓝 b)) (𝓝 R)) := by
  let i : Ioo a b → closure (Ioo a b) := inclusion subset_closure
  have hc := closure_Ioo hab.ne
  have pull (x : closure (Ioo a b)) :
      comap i (𝓝 x) = comap (Subtype.val : Ioo a b → ℝ) (𝓝 (x : ℝ)) := by
    rw [nhds_subtype, comap_comap]
    rfl
  constructor
  · intro hu
    obtain ⟨F, hF, _, heq, _⟩ := scalarExtensionToClosure _ f hu
    have lim (x : closure (Ioo a b)) :
        Tendsto f (comap Subtype.val (𝓝 (x : ℝ))) (𝓝 (F x)) := by
      rw [← pull x, show f = F ∘ i from (funext heq).symm]
      exact (hF.tendsto x).comp tendsto_comap
    exact ⟨⟨_, lim ⟨a, by rw [hc]; exact left_mem_Icc.mpr hab.le⟩⟩,
      ⟨_, lim ⟨b, by rw [hc]; exact right_mem_Icc.mpr hab.le⟩⟩⟩
  · rintro ⟨ha, hb⟩
    have hi : IsUniformInducing i :=
      (isUniformEmbedding_set_inclusion subset_closure).isUniformInducing
    have hd : DenseRange i := (denseRange_inclusion_iff subset_closure).2 subset_rfl
    have di := hi.isDenseInducing hd
    have hF : Continuous (di.extend f) := by
      apply di.continuous_extend
      intro x
      rw [pull]
      have hx : (x : ℝ) ∈ Icc a b := hc.le x.property
      rcases hx.1.eq_or_lt with h | h
      · rw [← h]
        exact ha
      rcases hx.2.eq_or_lt with k | k
      · rw [k]
        exact hb
      let y : Ioo a b := ⟨x, h, k⟩
      refine ⟨f y, ?_⟩
      simpa only [nhds_subtype] using hf.tendsto y
    have : CompactSpace (closure (Ioo a b)) :=
      isCompact_iff_compactSpace.mp (by rw [hc]; exact isCompact_Icc)
    rw [show f = di.extend f ∘ i from (funext (di.extend_eq hf)).symm]
    exact (heineCantor hF).comp hi.uniformContinuous

end FourVolumes.AN01
