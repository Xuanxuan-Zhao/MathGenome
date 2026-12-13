import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.RationalSuccessors
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.RationalBlowup
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.RationalLocal
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory IsLocalRing TopologicalSpace
open Specs.SchemeFoundations.NormalSchemes (isNormal)
open Specs.SchemeFoundations.BlowupOfIdeal
open SchemeFoundations.LineBundles (unit)
open GeoVolumeTwo.RationalSections
open private genericIso genericMem finiteIff from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ExceptionalSet
open private finiteFiber_of_valuationRing from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RegularSurfaceBirationalIsomorphismLocus
open private unit_isQuasicoherent from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SectionDenominators

universe u
namespace GeoVolumeTwo.RationalSuccessors
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

private lemma stalkBound {X : Scheme.{u}} (x : X) :
    ringDimension (X.presheaf.stalk x) ≤ schemeDimension X := by
  rw [ringDimension, ringKrullDim_stalk_eq_coheight]
  exact (Order.coheight_le_krullDim x).trans_eq
    (Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := X))).symm

/-- A modification of a normal integral scheme of dimension below two
is an isomorphism. Each non-generic stalk is a DVR. -/
lemma isoOfSmallDimension {X Y : Scheme.{u}} [IsNoetherian X]
    (hn : isNormal X) (hd : schemeDimension X < 2)
    (f : Y ⟶ X) (hf : IsModification f) : IsIso f := by
  obtain ⟨_, _, _, hb⟩ := hf
  obtain ⟨_, _⟩ := genericIso f hb
  apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict (P := .isomorphisms _)
  intro x
  have hx := (stalkBound x).trans_lt hd
  rw [ringDimension, ringKrullDim_stalk_eq_coheight] at hx
  obtain ⟨n, he, hn2⟩ := ENat.le_natCast_iff.mp
    (WithBot.coe_le_coe.mp hx.le : Order.coheight x ≤ (2 : ℕ))
  obtain rfl | rfl | rfl : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  · have ht : (⊤ : X) ≤ x := (Order.coheight_eq_zero.mp he) le_top
    have eq : genericPoint X = x :=
      ((Scheme.le_iff_specializes.mp ht).antisymm (genericPoint_specializes x)).eq.symm
    subst x
    exact genericMem f hn
  · have d : ringKrullDim (X.presheaf.stalk x) = 1 := by
      rw [ringKrullDim_stalk_eq_coheight, he]
      rfl
    have t := RegDepth.dimensionOne (X.presheaf.stalk x) d
    have := t.2.mp (t.1.mp (hn x).2)
    exact (finiteIff f hn x).mp (finiteFiber_of_valuationRing f x)
  · rw [he] at hx
    exact (lt_irrefl _ hx).elim

private lemma smallVanishing (A : CommRingCat.{u}) [IsNoetherianRing A] [IsDomain A]
    [IsIntegrallyClosed A] (hd : schemeDimension (Spec A) < 2) :
    NormalModificationVanishing (Spec A) := by
  have hn : isNormal (Spec A) := by
    intro x
    have := isIntegrallyClosed_of_isLocalization (Localization.AtPrime x.asIdeal)
      x.asIdeal.primeCompl x.asIdeal.primeCompl_le_nonZeroDivisors
    exact ⟨inferInstance, IsIntegrallyClosed.of_equiv
      (Spec.stalkIso A x).commRingCatIsoToRingEquiv.symm⟩
  intro Y f hf
  have := isoOfSmallDimension hn hd f hf.1
  have := unit_isQuasicoherent Y
  have := isAffine_of_isAffineHom f
  exact ModuleCat.isZero_iff_subsingleton.mp (ZCoh.acyclicity.1 Y (unit Y) 1 (by decide))

lemma localVanishing (X : Scheme.{u}) [IsIntegral X] [IsNoetherian X]
    (hn : isNormal X) (hs : SurfacePresentation X) (hv : NormalModificationVanishing X)
    (h₂ : Subsingleton ((cohomology (X := X) ⊤ 2).obj (unit X)))
    (z : X) (hc : IsClosed ({z} : Set X)) :
    NormalModificationVanishing (Spec (X.presheaf.stalk z)) := by
  have h := stalkBound z
  rcases (h.trans hs.1).lt_or_eq with hd | hd
  · have := (hn z).2
    apply smallVanishing
    exact lt_of_eq_of_lt (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _) hd
  · have dim : schemeDimension X = 2 := le_antisymm hs.1 (hd ▸ h)
    have van := RationalLocal.globalCriterion X hn dim hv h₂
    exact (RationalLocal.localCriterion X hn hs van z hc hd).2.2.2.2

theorem result : Specs.GeoVolumeTwo.RationalSuccessors.result.{u} := by
  intro A _ _ _ _ _ hd hs hr
  let B := blowup (Spec A) (center A)
  obtain ⟨hB, _, _, _, hm, _, hcoh, _⟩ := RationalBlowup.result A hd hs hr
  have : IsProper B.hom := hm.1.2.2.1
  have := ContractedInjection.noeth B.hom
  have pres := (SurfaceModels.modification B.hom hm.1 hs).1
  have hv : NormalModificationVanishing B.left := by
    intro Y q hq
    exact hr Y (q ≫ B.hom) ⟨ContractedInjection.comp hq.1 hm.1, hq.2⟩
  intro _ z _ hc
  exact localVanishing B.left hm.2 pres hv (hcoh 2 (by decide)) z hc

end GeoVolumeTwo.RationalSuccessors
