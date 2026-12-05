import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.InjectiveShrinking
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.ManifoldTopology

import MathGenome.Internal.SmoothManifoldCalculus.Geo06.ManifoldTopology
namespace Geo06.InjectiveShrinking

open Set Topology

/-- A locally finite cover of the open target lets us discard all failures of
the corresponding local injectivity conditions at once. -/
theorem injective_shrinking_conditional.{u, v}
    (locallyCompact : Specs.Geo06.ManifoldTopology.locallyCompactSpaceType.{v}) :
    Specs.Geo06.InjectiveShrinking.injective_shrinkingType.{u, v} := by
  intro U N _ _ n kind A F S hF hEmb hImage hLocal
  classical
  let : T2Space N := A.hausdorff
  let : SecondCountableTopology N := A.secondCountable
  let : LocallyCompactSpace N := locallyCompact A
  obtain ⟨O, C, hO, hC, hSC⟩ := hImage
  let : LocallyCompactSpace O := hO.locallyCompactSpace
  let T := F ⁻¹' O
  let f : T → O := fun x => ⟨F x.val, x.property⟩
  have hf : Continuous f := (hF.comp continuous_subtype_val).subtype_mk _
  have cover : ∀ y : O, ∃ (D : Set U) (B : Set O),
      IsOpen D ∧ InjOn F D ∧ IsOpen B ∧ y ∈ B ∧
        ∀ s : S, ∀ hs : F s.val ∈ O, (⟨F s.val, hs⟩ : O) ∈ B → s.val ∈ D := by
    intro y
    by_cases hy : y.val ∈ C
    · have hyImage : y.val ∈ F '' S := hSC.symm ▸ ⟨y.property, hy⟩
      obtain ⟨s, hs, hsy⟩ := hyImage
      obtain ⟨D, hD, hsD, hInj⟩ := hLocal s hs
      obtain ⟨B, hB, hEq⟩ := hEmb.isInducing.isOpen_iff.mp
        (hD.preimage (continuous_subtype_val : Continuous (Subtype.val : S → U)))
      have hsB : F s ∈ B :=
        show (⟨s, hs⟩ : S) ∈ (fun s : S => F s) ⁻¹' B from
          hEq.symm ▸ hsD
      refine ⟨D, Subtype.val ⁻¹' B, hD, hInj, hB.preimage continuous_subtype_val,
        (show y.val ∈ B from hsy ▸ hsB), ?_⟩
      intro t _ htB
      have ht : t ∈ (fun s : S => F s) ⁻¹' B := htB
      rw [hEq] at ht
      exact ht
    · refine ⟨∅, Subtype.val ⁻¹' Cᶜ, isOpen_empty, injOn_empty _,
        hC.isOpen_compl.preimage continuous_subtype_val, hy, ?_⟩
      intro s _ hNotC
      have hsImage : F s.val ∈ F '' S := mem_image_of_mem F s.property
      exact (hNotC (show F s.val ∈ O ∩ C from hSC ▸ hsImage).2).elim
  choose D B hD hInj hB hyB hBD using cover
  have smallCover : ∀ y : O, ∃ E : Set O, y ∈ E ∧ IsOpen E ∧ closure E ⊆ B y := by
    intro y
    obtain ⟨E, ⟨hyE, hE⟩, hEB⟩ :=
      (nhds_basis_opens y).nhds_closure.mem_iff.mp ((hB y).mem_nhds (hyB y))
    exact ⟨E, hyE, hE, hEB⟩
  choose E hyE hE hEB using smallCover
  obtain ⟨W, _, hWCover, hWFinite, hWE⟩ :=
    precise_refinement E hE (iUnion_eq_univ_iff.mpr fun y => ⟨y, hyE y⟩)
  let bad : O → Set T := fun y => f ⁻¹' closure (W y) \ Subtype.val ⁻¹' D y
  have hBadClosed : IsClosed (⋃ y, bad y) :=
    ((hWFinite.closure.preimage_continuous hf).subset fun _ => sdiff_subset).isClosed_iUnion
      fun y => (isClosed_closure.preimage hf).sdiff ((hD y).preimage continuous_subtype_val)
  let V : Set T := (⋃ y, bad y)ᶜ
  have hVOpen : IsOpen V := hBadClosed.isOpen_compl
  have memLocal {x : T} (hx : x ∈ V) {y : O} (hxy : f x ∈ W y) : x.val ∈ D y := by
    by_contra hxD
    exact hx (mem_iUnion.mpr ⟨y, subset_closure hxy, hxD⟩)
  refine ⟨Subtype.val '' V, (hO.preimage hF).isOpenMap_subtype_val V hVOpen, ?_, ?_⟩
  · intro s hs
    have hsImage : F s ∈ F '' S := mem_image_of_mem F hs
    have hsO : F s ∈ O := (show F s ∈ O ∩ C from hSC ▸ hsImage).1
    refine ⟨⟨s, hsO⟩, ?_, rfl⟩
    intro hsBad
    obtain ⟨y, hsy, hsNotD⟩ := mem_iUnion.mp hsBad
    exact hsNotD (hBD y ⟨s, hs⟩ hsO (hEB y (closure_mono (hWE y) hsy)))
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨z, hz, rfl⟩ hxz
    obtain ⟨y, hy⟩ := iUnion_eq_univ_iff.mp hWCover (f x)
    have hfEq : f x = f z := Subtype.ext hxz
    exact hInj y (memLocal hx hy) (memLocal hz (hfEq ▸ hy)) hxz

end Geo06.InjectiveShrinking

universe v8_closure_6581f6bc14e9bd2b_u0 v8_closure_6581f6bc14e9bd2b_u1
theorem _root_.«Geo06».«InjectiveShrinking».«injective_shrinking» : _root_.«Specs».«Geo06».«InjectiveShrinking».«injective_shrinkingType».{v8_closure_6581f6bc14e9bd2b_u0, v8_closure_6581f6bc14e9bd2b_u1} :=
  @_root_.«Geo06».«InjectiveShrinking».«injective_shrinking_conditional».{v8_closure_6581f6bc14e9bd2b_u0, v8_closure_6581f6bc14e9bd2b_u1} (@_root_.«Geo06».«ManifoldTopology».«locallyCompactSpace».{v8_closure_6581f6bc14e9bd2b_u1})
