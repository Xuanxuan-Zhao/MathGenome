import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaAffineTests

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u
noncomputable section
namespace GeoVolumeTwo.EtaAffineTests

theorem neighbourhood : Specs.GeoVolumeTwo.EtaAffineTests.neighbourhood.{u} := by
  intro S _ s
  obtain ⟨V,hV,hs,_⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp S.isBasis_affineOpens
    (show s ∈ (⊤ : S.Opens) from trivial)
  change IsAffineOpen V at hV
  obtain ⟨z,hz⟩ := (show s ∈ Set.range hV.fromSpec by rw [hV.range_fromSpec]; exact hs)
  refine ⟨Γ(S, V), IsLocallyNoetherian.component_noetherian ⟨V,hV⟩,
    hV.fromSpec, hV.isOpenImmersion_fromSpec, z, hz, ?_⟩
  intro c hc
  let W := S.basicOpen c
  have hW : IsAffineOpen W := hV.basicOpen c
  have hsW : s ∈ W := by
    rw [← hz]
    change z ∈ hV.fromSpec ⁻¹ᵁ S.basicOpen c
    rw [hV.fromSpec_preimage_basicOpen]
    exact hc
  let a := (homOfLE (S.basicOpen_le c)).op
  refine ⟨⟨W,hW⟩, hsW, S.presheaf.map a ≫ W.topIso.inv, ?_, ?_⟩
  · exact (S.toRingedSpace.isUnit_res_basicOpen c).map W.topIso.inv.hom
  · change W.ι = W.toScheme.toSpecΓ ≫ Spec.map (S.presheaf.map a ≫ W.topIso.inv) ≫ hV.fromSpec
    rw [Spec.map_comp, Category.assoc, hV.map_fromSpec hW a]
    exact (hW.toSpecΓ_fromSpec).symm

theorem testSquares : Specs.GeoVolumeTwo.EtaAffineTests.testSquares.{u} := by
  intro S U A X g _ i φ hi r l d
  let b := fun T : Over U => Spec.map (φ ≫ T.hom.appTop)
  have fac (T : Over U) : T.hom ≫ i = T.left.toSpecΓ ≫ b T ≫ g := by
    dsimp only [b]
    rw [hi, Spec.map_comp, Category.assoc, ← Scheme.toSpecΓ_naturality_assoc]
  have outer (T : Over U) : IsPullback (r T) (l T) X.hom (T.hom ≫ i) :=
    IsPullback.of_hasPullback X.hom _
  have right : IsPullback (projection X g) (structureMap X g) X.hom g :=
    IsPullback.of_hasPullback X.hom g
  have comm (T : Over U) : r T ≫ X.hom = (d T ≫ b T) ≫ g := by
    rw [(outer T).w]
    simp only [d, Category.assoc, ← fac T]
  let q := fun T : Over U => right.lift (r T) (d T ≫ b T) (comm T)
  have first (T : Over U) : q T ≫ projection X g = r T := right.lift_fst _ _ _
  refine ⟨q, fun T => ⟨first T, ?_, ?_⟩, ?_⟩
  · intro hT
    have lower : IsPullback (T.hom ≫ i) T.left.toSpecΓ (𝟙 S) (b T ≫ g) :=
      IsPullback.of_vert_isIso ⟨by rw [Category.comp_id, fac]⟩
    have big := (outer T).paste_vert lower
    rw [Category.comp_id] at big
    apply IsPullback.of_right _ (show q T ≫ structureMap X g = d T ≫ b T from
      right.lift_snd _ _ _) right
    rw [first]
    exact big
  · dsimp only [d]
    rw [Scheme.Hom.comp_appTop, Scheme.toSpecΓ_appTop, Iso.inv_hom_id_assoc]
  · intro T' T f h hr hl
    constructor
    · have : Mono (projection X g) := right.mono_fst_of_mono
      rw [← cancel_mono (projection X g), Category.assoc, first, first, hr]
    · dsimp only [d]
      rw [← Category.assoc, hl, Category.assoc, Scheme.toSpecΓ_naturality, Category.assoc]

end GeoVolumeTwo.EtaAffineTests
