import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.C06_GAMMA_DEF
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.GammaRestrict

open Filter
open scoped Topology ENNReal

namespace FourVolumeAnalysis.AN17

theorem gammaRestrict {X : Type u} [MetricSpace X] {F : ℕ → X → ℝ≥0∞}
    {G : X → ℝ≥0∞} (h : GammaConverges F G) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    GammaConverges (F ∘ φ) G := by
  intro x
  obtain ⟨lower, s, hs, upper⟩ := h x
  constructor
  · intro t ht
    let v := Function.extend φ t (fun _ => x)
    have he (k : ℕ) : v (φ k) = t k := hφ.injective.extend_apply _ _ k
    have hv : Tendsto v atTop (𝓝 x) := by
      intro U hU
      obtain ⟨N, hN⟩ := eventually_atTop.1 (ht.eventually hU)
      apply eventually_atTop.2
      refine ⟨φ N, fun j hj => ?_⟩
      by_cases hmem : ∃ k, φ k = j
      · obtain ⟨k, rfl⟩ := hmem
        rw [he]
        exact hN k (hφ.le_iff_le.mp hj)
      · unfold v
        rw [Function.extend_apply' _ _ _ hmem]
        exact mem_of_mem_nhds hU
    have bound := (lower v hv).trans
      (hφ.tendsto_atTop.liminf_le_liminf_comp (u := fun j => F j (v j)))
    simpa only [Function.comp_def, he] using bound
  · exact ⟨s ∘ φ, hs.comp hφ.tendsto_atTop,
      (hφ.tendsto_atTop.limsup_comp_le_limsup (u := fun j => F j (s j))).trans upper⟩

end FourVolumeAnalysis.AN17
