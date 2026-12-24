import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.JuliaStability
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.JuliaLaws
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.ParameterModels

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.AdditiveJulia
open Set Filter
open scoped Topology

namespace YeChenExp

open Specs.YeChenExp.AdditiveJulia (additiveJulia mem_additiveJulia_iff_type)
open Specs.YeChenExp.JuliaStability (additiveStabilityLocus_type
  additiveExp_mapsTo_additiveJulia_type isOpen_additiveStabilityLocus_type
  additiveJulia_surjOn_iff_type stable_fatou_zero_iff_nearby_type)

def additiveStabilityLocus_conditional : additiveStabilityLocus_type :=
  Specs.YeChenExp.JuliaStability.additiveStabilityLocus

private theorem additiveExp_mem_additiveJulia_iff
    (translateJulia : mem_additiveJulia_iff_type) (c z : ℂ) :
    additiveExp c z ∈ _root_.«Specs».«YeChenExp».«AdditiveJulia».«additiveJulia» c ↔ z ∈ _root_.«Specs».«YeChenExp».«AdditiveJulia».«additiveJulia» c := by
  have conjugacy := (additiveExp_conjugacy (expParameter c) c rfl).2 (z - c)
  have hz : z - c + c = z := sub_add_cancel z c
  change f (Complex.exp c) (z - c) + c = additiveExp c (z - c + c) at conjugacy
  rw [hz] at conjugacy
  have invariant : f (Complex.exp c) (z - c) ∈ J (Complex.exp c) ↔
      z - c ∈ J (Complex.exp c) := by
    have preimage : f (Complex.exp c) ⁻¹' J (Complex.exp c) = J (Complex.exp c) :=
      preimage_julia _ (Complex.exp_ne_zero c)
    exact Set.ext_iff.mp preimage (z - c)
  calc
    additiveExp c z ∈ _root_.«Specs».«YeChenExp».«AdditiveJulia».«additiveJulia» c ↔
        f (Complex.exp c) (z - c) + c ∈ _root_.«Specs».«YeChenExp».«AdditiveJulia».«additiveJulia» c := by rw [conjugacy]
    _ ↔ f (Complex.exp c) (z - c) ∈ J (Complex.exp c) := translateJulia c _
    _ ↔ z - c ∈ J (Complex.exp c) := invariant
    _ ↔ z - c + c ∈ _root_.«Specs».«YeChenExp».«AdditiveJulia».«additiveJulia» c := (translateJulia c _).symm
    _ ↔ z ∈ _root_.«Specs».«YeChenExp».«AdditiveJulia».«additiveJulia» c := by rw [hz]

theorem additiveExp_mapsTo_additiveJulia_conditional
    (translateJulia : mem_additiveJulia_iff_type) :
    additiveExp_mapsTo_additiveJulia_type :=
  fun c z hz => (additiveExp_mem_additiveJulia_iff translateJulia c z).2 hz

theorem isOpen_additiveStabilityLocus_conditional :
    isOpen_additiveStabilityLocus_type := by
  change IsOpen Specs.YeChenExp.JuliaStability.additiveStabilityLocus
  rw [isOpen_iff_mem_nhds]
  intro c hc
  rcases hc with ⟨U, hU, hc, h, continuousEval, intertwines⟩
  apply Filter.mem_of_superset (hU.mem_nhds hc)
  intro b hb
  let base : U := ⟨b, hb⟩
  refine ⟨U, hU, hb, fun d => (h base).symm.trans (h d), ?_, ?_⟩
  · exact continuousEval.comp
      (continuous_fst.prodMk ((h base).symm.continuous.comp continuous_snd))
  · intro d z
    obtain ⟨w, hw, hd⟩ := intertwines d ((h base).symm z)
    obtain ⟨v, hv, hb'⟩ := intertwines base ((h base).symm z)
    have hvw : v = w := Subtype.ext (hv.trans hw.symm)
    subst v
    refine ⟨h base w, ?_, ?_⟩
    · simpa only [Homeomorph.apply_symm_apply] using hb'
    · simpa only [Homeomorph.trans_apply, Homeomorph.symm_apply_apply] using hd

theorem additiveJulia_surjOn_iff_conditional
    (translateJulia : mem_additiveJulia_iff_type) : additiveJulia_surjOn_iff_type := by
  intro c
  change (additiveExp c '' _root_.«Specs».«YeChenExp».«AdditiveJulia».«additiveJulia» c = _root_.«Specs».«YeChenExp».«AdditiveJulia».«additiveJulia» c) ↔
    (0 : ℂ) ∈ Fatou (Complex.exp c)
  have omitted : c ∉ _root_.«Specs».«YeChenExp».«AdditiveJulia».«additiveJulia» c ↔ (0 : ℂ) ∈ Fatou (Complex.exp c) := by
    have atZero : c ∈ _root_.«Specs».«YeChenExp».«AdditiveJulia».«additiveJulia» c ↔ (0 : ℂ) ∉ Fatou (Complex.exp c) := by
      have translated : 0 + c ∈ _root_.«Specs».«YeChenExp».«AdditiveJulia».«additiveJulia» c ↔ (0 : ℂ) ∈ J (Complex.exp c) :=
        translateJulia c 0
      rw [zero_add] at translated
      exact translated
    rw [atZero, not_not]
  rw [← omitted]
  constructor
  · intro imageEq hc
    have hmem : c ∈ additiveExp c '' _root_.«Specs».«YeChenExp».«AdditiveJulia».«additiveJulia» c := imageEq.symm ▸ hc
    obtain ⟨z, _, hz⟩ := hmem
    apply Complex.exp_ne_zero z
    change Complex.exp z + c = c at hz
    exact add_right_cancel (show Complex.exp z + c = 0 + c by simpa only [zero_add] using hz)
  · intro hc
    apply Subset.antisymm
    · exact (additiveExp_mapsTo_additiveJulia_conditional translateJulia c).image_subset
    · intro z hz
      have hne : z - c ≠ 0 := sub_ne_zero.mpr (fun h => hc (h ▸ hz))
      have imagePoint : additiveExp c (Complex.log (z - c)) = z := by
        change Complex.exp (Complex.log (z - c)) + c = z
        rw [Complex.exp_log hne, sub_add_cancel]
      have preimagePoint : Complex.log (z - c) ∈ _root_.«Specs».«YeChenExp».«AdditiveJulia».«additiveJulia» c :=
        (additiveExp_mem_additiveJulia_iff translateJulia c _).mp (imagePoint.symm ▸ hz)
      exact ⟨_, preimagePoint, imagePoint⟩

private theorem additiveJulia_image_eq_iff_of_conjugacy {c d : ℂ}
    (h : _root_.«Specs».«YeChenExp».«AdditiveJulia».«additiveJulia» c ≃ₜ _root_.«Specs».«YeChenExp».«AdditiveJulia».«additiveJulia» d)
    (intertwines : ∀ z : _root_.«Specs».«YeChenExp».«AdditiveJulia».«additiveJulia» c, ∃ w : _root_.«Specs».«YeChenExp».«AdditiveJulia».«additiveJulia» c,
      (w : ℂ) = additiveExp c z ∧ (h w : ℂ) = additiveExp d (h z)) :
    additiveExp d '' _root_.«Specs».«YeChenExp».«AdditiveJulia».«additiveJulia» d = _root_.«Specs».«YeChenExp».«AdditiveJulia».«additiveJulia» d ↔
      additiveExp c '' _root_.«Specs».«YeChenExp».«AdditiveJulia».«additiveJulia» c = _root_.«Specs».«YeChenExp».«AdditiveJulia».«additiveJulia» c := by
  have intoBase : MapsTo (additiveExp c) (_root_.«Specs».«YeChenExp».«AdditiveJulia».«additiveJulia» c) (_root_.«Specs».«YeChenExp».«AdditiveJulia».«additiveJulia» c) := by
    intro z hz
    obtain ⟨w, hw, _⟩ := intertwines ⟨z, hz⟩
    exact hw ▸ w.property
  have intoTarget : MapsTo (additiveExp d) (_root_.«Specs».«YeChenExp».«AdditiveJulia».«additiveJulia» d) (_root_.«Specs».«YeChenExp».«AdditiveJulia».«additiveJulia» d) := by
    intro z hz
    obtain ⟨w, _, hw⟩ := intertwines (h.symm ⟨z, hz⟩)
    rw [Homeomorph.apply_symm_apply] at hw
    exact hw ▸ (h w).property
  constructor
  · intro ontoTarget
    apply Subset.antisymm intoBase.image_subset
    intro z hz
    let point : _root_.«Specs».«YeChenExp».«AdditiveJulia».«additiveJulia» c := ⟨z, hz⟩
    have inImage : (h point : ℂ) ∈ additiveExp d '' _root_.«Specs».«YeChenExp».«AdditiveJulia».«additiveJulia» d :=
      ontoTarget.symm ▸ (h point).property
    obtain ⟨y, hy, hyEq⟩ := inImage
    let preimage := h.symm ⟨y, hy⟩
    obtain ⟨w, hw, hTransport⟩ := intertwines preimage
    have same : h w = h point := by
      apply Subtype.ext
      rw [hTransport]
      simpa only [preimage, Homeomorph.apply_symm_apply] using hyEq
    have hwz : w = point := h.injective same
    exact ⟨preimage, preimage.property, hw.symm.trans (congrArg Subtype.val hwz)⟩
  · intro ontoBase
    apply Subset.antisymm intoTarget.image_subset
    intro z hz
    let point := h.symm ⟨z, hz⟩
    have inImage : (point : ℂ) ∈ additiveExp c '' _root_.«Specs».«YeChenExp».«AdditiveJulia».«additiveJulia» c :=
      ontoBase.symm ▸ point.property
    obtain ⟨y, hy, hyEq⟩ := inImage
    obtain ⟨w, hw, hTransport⟩ := intertwines ⟨y, hy⟩
    have hwz : w = point := Subtype.ext (hw.trans hyEq)
    have imageEq : additiveExp d (h ⟨y, hy⟩) = z := by
      rw [← hTransport, hwz]
      simp only [point, Homeomorph.apply_symm_apply]
    exact ⟨h ⟨y, hy⟩, (h ⟨y, hy⟩).property, imageEq⟩

theorem stable_fatou_zero_iff_nearby_conditional
    (translateJulia : mem_additiveJulia_iff_type) :
    stable_fatou_zero_iff_nearby_type := by
  intro c hc
  obtain ⟨U, hU, hc, h, _, intertwines⟩ := hc
  filter_upwards [hU.mem_nhds hc] with d hd
  rw [← additiveJulia_surjOn_iff_conditional translateJulia d,
    ← additiveJulia_surjOn_iff_conditional translateJulia c]
  exact additiveJulia_image_eq_iff_of_conjugacy (h ⟨d, hd⟩) (intertwines ⟨d, hd⟩)

end YeChenExp

theorem _root_.«YeChenExp».«additiveExp_mapsTo_additiveJulia» : _root_.«Specs».«YeChenExp».«JuliaStability».«additiveExp_mapsTo_additiveJulia_type» :=
  @_root_.«YeChenExp».«additiveExp_mapsTo_additiveJulia_conditional» (@_root_.«YeChenExp».«mem_additiveJulia_iff»)
theorem _root_.«YeChenExp».«additiveJulia_surjOn_iff» : _root_.«Specs».«YeChenExp».«JuliaStability».«additiveJulia_surjOn_iff_type» :=
  @_root_.«YeChenExp».«additiveJulia_surjOn_iff_conditional» (@_root_.«YeChenExp».«mem_additiveJulia_iff»)
def _root_.«YeChenExp».«additiveStabilityLocus» : _root_.«Specs».«YeChenExp».«JuliaStability».«additiveStabilityLocus_type» :=
  @_root_.«YeChenExp».«additiveStabilityLocus_conditional»
theorem _root_.«YeChenExp».«isOpen_additiveStabilityLocus» : _root_.«Specs».«YeChenExp».«JuliaStability».«isOpen_additiveStabilityLocus_type» :=
  @_root_.«YeChenExp».«isOpen_additiveStabilityLocus_conditional»
theorem _root_.«YeChenExp».«stable_fatou_zero_iff_nearby» : _root_.«Specs».«YeChenExp».«JuliaStability».«stable_fatou_zero_iff_nearby_type» :=
  @_root_.«YeChenExp».«stable_fatou_zero_iff_nearby_conditional» (@_root_.«YeChenExp».«mem_additiveJulia_iff»)
