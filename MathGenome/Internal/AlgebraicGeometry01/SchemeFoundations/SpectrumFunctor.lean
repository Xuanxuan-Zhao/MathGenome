import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.SpectrumFunctor

/-! The section and stalk maps of the affine spectrum morphism. -/

open AlgebraicGeometry CategoryTheory
open PrimeSpectrum (basicOpen)

universe u

namespace SchemeFoundations.SpectrumFunctor

open Specs.SchemeFoundations.AffineStructureSheaf (basicOpenIso)

theorem point_contraction : Specs.SchemeFoundations.SpectrumFunctor.point_contraction := by
  intro A B f q
  rfl

theorem preimage_basic_open : Specs.SchemeFoundations.SpectrumFunctor.preimage_basic_open := by
  intro A B f a
  exact SpecMap_preimage_basicOpen f a

set_option backward.isDefEq.respectTransparency false in
theorem basic_open_map_eq_localization :
    Specs.SchemeFoundations.SpectrumFunctor.basic_open_map_eq_localization := by
  intro A B f a
  apply IsLocalization.ringHom_ext (Submonoid.powers a)
  apply RingHom.ext
  intro x
  change (Spec.map f).appLE (basicOpen a) (basicOpen (f a))
      (SpecMap_preimage_basicOpen f a).symm.le
      (basicOpenIso A a (algebraMap A _ x)) =
    basicOpenIso B (f a)
      (IsLocalization.Away.map (Localization.Away a) (Localization.Away (f a)) f.hom a
        (algebraMap A _ x))
  rw [AlgEquiv.commutes, Spec.map_appLE]
  change StructureSheaf.comap f.hom (basicOpen a) (basicOpen (f a))
      (SpecMap_preimage_basicOpen f a).symm.le (algebraMap A _ x) =
    basicOpenIso B (f a)
      (IsLocalization.Away.map (Localization.Away a) (Localization.Away (f a)) f.hom a
        (algebraMap A _ x))
  rw [StructureSheaf.comap_basicOpen, IsLocalization.map_eq, IsLocalization.Away.map,
    IsLocalization.map_eq, AlgEquiv.commutes]

set_option backward.isDefEq.respectTransparency false in
theorem stalk_map_eq_localization :
    Specs.SchemeFoundations.SpectrumFunctor.stalk_map_eq_localization := by
  intro A B f q
  apply RingHom.ext
  intro x
  change (Spec.sheafedSpaceMap f).hom.stalkMap q
      (StructureSheaf.stalkIso A (PrimeSpectrum.comap f.hom q) x) =
    StructureSheaf.stalkIso B q
      (Localization.localRingHom (PrimeSpectrum.comap f.hom q).asIdeal q.asIdeal f.hom rfl x)
  have h := localRingHom_comp_stalkIso_apply f q
    (StructureSheaf.stalkIso A (PrimeSpectrum.comap f.hom q) x)
  change StructureSheaf.stalkIso B q
      (Localization.localRingHom (PrimeSpectrum.comap f.hom q).asIdeal q.asIdeal f.hom rfl
        ((StructureSheaf.stalkIso A (PrimeSpectrum.comap f.hom q)).symm
          (StructureSheaf.stalkIso A (PrimeSpectrum.comap f.hom q) x))) = _ at h
  rw [AlgEquiv.symm_apply_apply] at h
  exact h.symm

theorem localized_stalk_map_comap :
    Specs.SchemeFoundations.SpectrumFunctor.localized_stalk_map_comap := by
  intro A B f q
  dsimp only
  simp only [Localization.AtPrime.map_eq_maximalIdeal]
  have := Localization.isLocalHom_localRingHom
    (PrimeSpectrum.comap f.hom q).asIdeal q.asIdeal f.hom rfl
  exact IsLocalRing.maximalIdeal_comap _

theorem map_identity : Specs.SchemeFoundations.SpectrumFunctor.map_identity :=
  Spec.map_id

theorem map_composition : Specs.SchemeFoundations.SpectrumFunctor.map_composition :=
  @Spec.map_comp

end SchemeFoundations.SpectrumFunctor
