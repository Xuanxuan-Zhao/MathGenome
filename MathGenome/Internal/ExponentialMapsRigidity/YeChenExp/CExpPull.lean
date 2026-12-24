import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.ExpLaws
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.PuncturedModel
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CExpPull

open Set

namespace YeChenExp

open Specs.YeChenExp.CExpPull

theorem f_preimage_biholomorphic : f_preimage_biholomorphic_type := by
  intro c U hc hU hsU _ h0 z hz
  change z ∈ f c ⁻¹' U at hz
  have hsubset : U ⊆ ({0}ᶜ : Set ℂ) :=
    fun _ hw hw0 => h0 ((mem_singleton_iff.mp hw0).symm ▸ hw)
  obtain ⟨g, hgopen, hg, _, hgm, hfm, hleft, hright⟩ :=
    Cover.holomorphic_component_sheet Cover.plane_atlas Cover.plane_atlas
      (f_universal_cover hc).1 hU hsU hsubset (mem_univ z) hz
  simp only [univ_inter] at hgopen hgm hfm hleft
  exact ⟨g, ⟨hgopen, fun w _ => (hasDerivAt_f c w).differentiableAt⟩,
    (Cover.plane_holomorphic_iff U g).mp hg, hfm, hgm, hleft, hright⟩

theorem f_preimage_universal : f_preimage_universal_type := by
  intro c U hc hU hsU _ h0
  let scale := Homeomorph.mulLeft₀ c hc
  have hscaled0 : (0 : ℂ) ∈ scale ⁻¹' U := by
    change c * 0 ∈ U
    rwa [mul_zero]
  -- The full inverse image is the inverse image under exp of the rescaled domain.
  have hsc : IsSimplyConnected (f c ⁻¹' U) :=
    (exp_preimage_universal (hU.preimage scale.continuous)
      (scale.isSimplyConnected_preimage.mpr hsU) hscaled0).1
  have hcov := Cover.holomorphic_cover_restrict Cover.plane_atlas Cover.plane_atlas
    (f_universal_cover hc).1 (hU.sdiff isClosed_singleton) (sdiff_subset_compl U {0})
  have hsource : univ ∩ f c ⁻¹' (U \ {0}) = f c ⁻¹' U := by
    ext z
    simp [f_ne_zero hc z]
  rw [hsource] at hcov
  exact ⟨hsc.isPathConnected.isConnected, hsc, hcov⟩

end YeChenExp
