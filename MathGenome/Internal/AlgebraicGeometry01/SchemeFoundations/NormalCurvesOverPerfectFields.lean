import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.NormalCurvesOverPerfectFields
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothnessAndGeometricRegularityOverField
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.RingTheory.Etale.Field
import MathGenome.Internal.AdvancedCommutativeAlgebra.AdvCommAlg.Normality.DimensionOneDVR
import MathGenome.Internal.AdvancedCommutativeAlgebra.AdvCommAlg.Normality.EtaleLocalNumerics

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace SchemeFoundations.NormalCurvesOverPerfectFields

theorem stalkIsFieldOrDVR :
    Specs.SchemeFoundations.NormalCurvesOverPerfectFields.stalkIsFieldOrDVRType.{u} := by
  intro k _ X f hcurve hnormal
  let : IsIntegral X := hcurve.1
  let : LocallyOfFiniteType f := hcurve.2.1
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  intro x
  let R := X.presheaf.stalk x
  let : IsIntegrallyClosed R := (hnormal x).2
  by_cases hfield : IsField R
  · exact Or.inl hfield
  · have hle : ringKrullDim R ≤ 1 := by
      rw [ringKrullDim_stalk_eq_coheight,
        ← Order.coheight_orderIso (irreducibleSetEquivPoints (α := X)).symm]
      exact (Order.coheight_le_krullDim _).trans_eq hcurve.2.2.2
    have hpos : 0 < ringKrullDim R := by
      refine lt_of_not_ge fun h ↦ hfield ?_
      let : Ring.KrullDimLE 0 R := Ring.krullDimLE_iff.mpr h
      exact Ring.KrullDimLE.isField_of_isDomain
    have hdim : ringKrullDim R = 1 := le_antisymm hle (Order.succ_le_of_lt hpos)
    have hDVR := AdvCommAlg.Normality.dimension_one_dvr_equivalences R hdim
    exact Or.inr (hDVR.2.mp (hDVR.1.mp inferInstance))

/-- A stalk of an étale source is regular when the stalk below it is regular. -/
private lemma regularStalk_of_etale {X Y : Scheme.{u}} (f : X ⟶ Y)
    [Etale f] [IsLocallyNoetherian Y] (x : X)
    (h : IsRegularLocalRing (Y.presheaf.stalk (f x))) :
    IsRegularLocalRing (X.presheaf.stalk x) := by
  obtain ⟨U, hU, hxU, _⟩ :=
    exists_isAffineOpen_mem_and_subset (U := (⊤ : Y.Opens)) (x := f x) (by simp)
  obtain ⟨V, hV, hxV, hVU⟩ :=
    exists_isAffineOpen_mem_and_subset (U := f ⁻¹ᵁ U) (x := x) hxU
  let A := Γ(Y, U)
  let B := Γ(X, V)
  let φ := f.appLE U V hVU
  let : Algebra A B := φ.hom.toAlgebra
  let : Algebra.Etale A B := (f.etale_appLE hU hV hVU).toAlgebra
  let : IsNoetherianRing A := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  let p := hU.primeIdealOf ⟨f x, hxU⟩
  let q := hV.primeIdealOf ⟨x, hxV⟩
  let := Y.presheaf.algebra_section_stalk ⟨f x, hxU⟩
  let := X.presheaf.algebra_section_stalk ⟨x, hxV⟩
  let : IsLocalization.AtPrime (Y.presheaf.stalk (f x)) p.asIdeal :=
    hU.isLocalization_stalk ⟨f x, hxU⟩
  let : IsLocalization.AtPrime (X.presheaf.stalk x) q.asIdeal :=
    hV.isLocalization_stalk ⟨x, hxV⟩
  have hp : q.comap (algebraMap A B) = p :=
    IsAffineOpen.comap_primeIdealOf_appLE U hU V hV hVU hxV
  let R := Localization.AtPrime (q.asIdeal.under A)
  let S := Localization.AtPrime q.asIdeal
  have hR : IsRegularLocalRing R := by
    change IsRegularLocalRing (Localization.AtPrime (q.comap (algebraMap A B)).asIdeal)
    rw [hp]
    exact IsRegularLocalRing.of_ringEquiv
      (IsLocalization.algEquiv p.asIdeal.primeCompl (Y.presheaf.stalk (f x))
        (Localization.AtPrime p.asIdeal)).toRingEquiv
  obtain ⟨hB, hq⟩ := AdvCommAlg.Normality.etale_local_numerics A B
  obtain ⟨_, _, _, _, hdim, _, hcot⟩ := hq q
  let : IsRegularLocalRing S := by
    rw [IsRegularLocalRing.iff_finrank_cotangentSpace, ← hcot.2, ← hdim]
    exact (IsRegularLocalRing.iff_finrank_cotangentSpace R).mp hR
  exact IsRegularLocalRing.of_ringEquiv
    (IsLocalization.algEquiv q.asIdeal.primeCompl S (X.presheaf.stalk x)).toRingEquiv

theorem geometricallyRegular :
    Specs.SchemeFoundations.NormalCurvesOverPerfectFields.geometricallyRegularType.{u} := by
  intro k _ _ X f hcurve hnormal L _ _ _
  let : LocallyOfFiniteType f := hcurve.2.1
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  let : Algebra.FormallyEtale k L := Algebra.FormallyEtale.of_isSeparable k L
  let : Algebra.FinitePresentation k L := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  let : Algebra.Etale k L := ⟨inferInstance, inferInstance⟩
  let g := Spec.map (CommRingCat.ofHom (algebraMap k L))
  let : Etale g :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr inferInstance)
  intro x
  let π := pullback.fst f g
  apply regularStalk_of_etale π x
  let : IsIntegral X := hcurve.1
  rcases stalkIsFieldOrDVR f hcurve hnormal (π x) with hfield | hdvr
  · let := hfield.toField
    infer_instance
  · infer_instance

theorem smooth :
    Specs.SchemeFoundations.NormalCurvesOverPerfectFields.smoothType.{u} := by
  intro k _ _ X f hcurve hnormal
  let : LocallyOfFiniteType f := hcurve.2.1
  exact (smooth_iff_geometricallyRegularOverField f).mpr (geometricallyRegular f hcurve hnormal)

end SchemeFoundations.NormalCurvesOverPerfectFields
