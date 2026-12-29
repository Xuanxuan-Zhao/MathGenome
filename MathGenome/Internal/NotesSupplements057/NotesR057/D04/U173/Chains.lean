import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D04.U173.Chains
import MathGenome.Internal.MultivariableAnalysis.D04.C15.FiniteGeometricPatchIntegrals

/-! R057-D04-173. Keep the source indices until passage to the additive chain. -/
noncomputable section
open Set
open Specs.NotesR057.D04.U173.Chains

namespace NotesR057.D04.U173.Chains

abbrev signInt := Model.signInt
abbrev Owner := @Model.Owner
abbrev Occurrence := @Model.Occurrence
abbrev original := @Model.original
abbrev chain := @Model.chain
abbrev boundary := @Model.boundary

theorem signInt_cast : signInt_castType := by
  intro s
  rcases s.property with h | h <;> norm_num [Model.signInt, h]

theorem original_chain : original_chainType := by
  intro d n m O P a
  unfold Model.chain
  rw [Fintype.sum_sigma]
  rfl

theorem local_patch : local_patchType := by
  intro d n O hO S f hS hf he
  obtain ⟨P, hP, hmap⟩ := D04.GeometricPatches.patch_of_local_extensions O hO S f hS hf he
  refine ⟨P, hP, hmap, ?_⟩
  intro s hzero
  exact ⟨⟨P, s, fun h => hP.symm ▸ hzero h⟩, rfl, rfl⟩

theorem chart_transport : chart_transportType := by
  intro d n O B o P f s he hc u hu
  obtain ⟨U, c, hU, hmem, hsub, heq, hs⟩ := hc u hu
  exact ⟨U, c, hU, hmem, hsub, fun _ hx => (he hx.1).trans (heq hx), hs⟩

theorem matching_transport : matching_transportType := by
  intro d n O P Q f g w v δ h hp hq he hw
  constructor
  · intro x hx
    exact ((hp (subset_closure hx)).trans (he hx)).trans
      (hq (subset_closure (h.bijective.mapsTo hx))).symm
  · rintro _ ⟨y, hy, rfl⟩
    exact hw ⟨y, hy, (hq (subset_closure hy)).symm⟩

end NotesR057.D04.U173.Chains
