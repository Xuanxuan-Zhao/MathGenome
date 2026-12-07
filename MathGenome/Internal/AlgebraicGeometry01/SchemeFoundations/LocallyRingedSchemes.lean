import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.LocallyRingedSchemes

/-! The canonical affine chart on a principal open and restriction to open subschemes. -/

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open PrimeSpectrum (basicOpen)

universe u

namespace SchemeFoundations.LocallyRingedSchemes

theorem local_hom_iff_maximal_ideal : Specs.SchemeFoundations.LocallyRingedSchemes.local_hom_iff_maximal_ideal := by
  intro R S _ _ _ _ f
  exact (IsLocalRing.local_hom_TFAE f).out 1 5

theorem stalk_map_locality : Specs.SchemeFoundations.LocallyRingedSchemes.stalk_map_locality := by
  intro X Y f x
  exact IsLocalRing.maximalIdeal_comap (f.stalkMap x).hom

theorem spectrum_structure_sheaf : Specs.SchemeFoundations.LocallyRingedSchemes.spectrum_structure_sheaf := by
  intro R
  rfl

theorem affine_iff_spectrum : Specs.SchemeFoundations.LocallyRingedSchemes.affine_iff_spectrum := by
  intro X
  constructor
  · intro h
    exact ⟨_, ⟨X.isoSpec⟩⟩
  · rintro ⟨R, ⟨e⟩⟩
    exact IsAffine.of_isIso e.hom

/-- The spectrum of the localization is the open subscheme defined by the
denominator. -/
noncomputable def principalOpenIso (R : CommRingCat.{u}) (f : R) :
    Spec (CommRingCat.of (Localization.Away f)) ≅
      Scheme.Opens.toScheme (X := Spec R) (basicOpen f) :=
  (basicOpenIsoSpecAway f).symm

theorem principal_open_over_spectrum : Specs.SchemeFoundations.LocallyRingedSchemes.principal_open_over_spectrum := by
  intro R f
  change (basicOpenIsoSpecAway f).inv ≫ _ = _
  rw [Iso.inv_comp_eq, basicOpenIsoSpecAway_hom_SpecMap]

theorem principal_open_contraction : Specs.SchemeFoundations.LocallyRingedSchemes.principal_open_contraction := by
  intro R f q
  have h := principal_open_over_spectrum R f
  exact congrArg (fun m : Spec (CommRingCat.of (Localization.Away f)) ⟶ Spec R => m q) h

/-- Inverting a product is equivalent to inverting both factors. -/
noncomputable def successiveLocalizationIso (R : CommRingCat.{u}) (f g : R) :
    Localization.Away (f * g) ≃ₐ[R] Localization.Away (algebraMap R (Localization.Away f) g) :=
  IsLocalization.algEquiv (Submonoid.powers (f * g)) _ _

set_option backward.isDefEq.respectTransparency false in
theorem principal_open_sections : Specs.SchemeFoundations.LocallyRingedSchemes.principal_open_sections := by
  intro R f g
  let B := CommRingCat.of (Localization.Away f)
  let u : R ⟶ B := CommRingCat.ofHom (algebraMap R B)
  let W := basicOpen (algebraMap R B g)
  let P (φ : Spec B ⟶ Spec R) : Prop :=
    ∃ h : W = φ ⁻¹ᵁ basicOpen (f * g),
      (φ.appLE (basicOpen (f * g)) W h.le).hom.comp
          (Specs.SchemeFoundations.AffineStructureSheaf.basicOpenIso R (f * g)).toRingEquiv.toRingHom =
        (Specs.SchemeFoundations.AffineStructureSheaf.basicOpenIso B
          (algebraMap R B g)).toRingEquiv.toRingHom.comp
          (successiveLocalizationIso R f g).toRingEquiv.toRingHom
  change P ((principalOpenIso R f).hom ≫ Scheme.Opens.ι (X := Spec R) (basicOpen f))
  refine Eq.mpr (congrArg P (principal_open_over_spectrum R f)) ?_
  dsimp only [P]
  have hw : W = Spec.map u ⁻¹ᵁ basicOpen (f * g) := by
    rw [SpecMap_preimage_basicOpen, show u (f * g) = algebraMap R B f * algebraMap R B g
      from map_mul (algebraMap R B) f g, PrimeSpectrum.basicOpen_mul]
    have hf : (⊤ : Opens (PrimeSpectrum B)) ≤ basicOpen (algebraMap R B f) := by
      intro q _
      exact q.asIdeal.notMem_of_isUnit (IsLocalization.Away.algebraMap_isUnit (S := B) f)
    rw [top_unique hf, top_inf_eq]
  refine ⟨hw, ?_⟩
  apply IsLocalization.ringHom_ext (Submonoid.powers (f * g))
  apply RingHom.ext
  intro a
  change StructureSheaf.comap (algebraMap R B) (basicOpen (f * g)) W hw.le
      (Specs.SchemeFoundations.AffineStructureSheaf.basicOpenIso R (f * g) (algebraMap R _ a)) =
    Specs.SchemeFoundations.AffineStructureSheaf.basicOpenIso B (algebraMap R B g)
      (successiveLocalizationIso R f g (algebraMap R _ a))
  rw [AlgEquiv.commutes, AlgEquiv.commutes,
    IsScalarTower.algebraMap_apply R B (Localization.Away (algebraMap R B g)), AlgEquiv.commutes]
  apply Subtype.ext
  funext p
  rw [StructureSheaf.comap_apply]
  exact Localization.localRingHom_to_map _ _ _ _ _

theorem open_restriction_presheaf : Specs.SchemeFoundations.LocallyRingedSchemes.open_restriction_presheaf := by
  intro X U
  rfl

/-- Stalks compare canonically under restriction to an open subset. -/
noncomputable def openStalkIso (X : Scheme.{u}) (U : X.Opens) (x : U) :
    U.toScheme.presheaf.stalk x ≅ X.presheaf.stalk x.val :=
  U.stalkIso x

theorem open_stalk_iso_inv : Specs.SchemeFoundations.LocallyRingedSchemes.open_stalk_iso_inv := by
  intro X U x
  exact U.stalkIso_inv x

theorem open_subset_has_affine_neighborhood : Specs.SchemeFoundations.LocallyRingedSchemes.open_subset_has_affine_neighborhood := by
  intro X U x
  obtain ⟨V, hV, hx, _⟩ := exists_isAffineOpen_mem_and_subset
    (X := U.toScheme) (U := ⊤) (x := x) (by trivial)
  have : IsAffine V.toScheme := hV
  exact ⟨V, hx, _, ⟨V.toScheme.isoSpec⟩⟩

end SchemeFoundations.LocallyRingedSchemes
