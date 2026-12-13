import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Divisors
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.RegDepth
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierWeilComparison
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory Order TopologicalSpace
open SchemeFoundations SchemeFoundations.DivisorSpecs
open SchemeFoundations.CartierAndWeilDivisors (exists_equation)
open SchemeFoundations.CartierWeilComparison (stalk_isDVR)
open private toAssociatedModule_isIso fractional_stalk_of_representative
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierAndWeilDivisors
open private affine_prime_height
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierWeilComparison

universe u
noncomputable section
namespace GeoVolumeTwo.Divisors

abbrev WeilDiv := DivisorSpecs.WeilDiv.{u}
abbrev WeilClassGroup := DivisorSpecs.WeilClassGroup.{u}
abbrev principalWeilSubgroup := DivisorSpecs.PrincipalWeil.{u}
abbrev weilCoefficient := @DivisorSpecs.weilCoefficient.{u}

theorem cartierPicard : CartierPicardSpecs.Comparison.{u} := CartierPicard.comparison
theorem comparison : CartierWeilSpecs.Comparison.{u} := CartierWeilComparison.comparison
theorem heightOneDVR : CartierWeilSpecs.HeightOneDVR.{u} := CartierWeilComparison.heightOneDVR
theorem normalizedOrder : DivisorSpecs.NormalizedOrder.{u} := CartierAndWeilDivisors.normalizedOrder
theorem principalComparison : DivisorSpecs.PrincipalWeilComparison.{u} :=
  CartierAndWeilDivisors.principalWeilComparison
theorem associatedLine : DivisorSpecs.AssociatedLine.{u} := CartierAndWeilDivisors.associatedLine

theorem finiteSupport : Specs.GeoVolumeTwo.Divisors.finiteSupport.{u} := by
  intro X _ D
  exact ⟨D.val.finite_support, fun _ hx => D.property hx⟩

theorem sectionsIdentification : Specs.GeoVolumeTwo.Divisors.sectionsIdentification.{u} := by
  intro X _ D
  refine ⟨toAssociatedModule_isIso D, ?_⟩
  intro U s
  cases isEmpty_or_nonempty U with
  | inl h => exact ⟨0, fun x => (h.false x).elim⟩
  | inr h =>
    let := U.isOpen.isOpenEmbedding_subtypeVal.preirreducibleSpace
    obtain ⟨y⟩ := h
    have hc : IsLocallyConstant (fractionalValue s) := s.val.property
    exact ⟨fractionalValue s y, fun x => hc.apply_eq_of_preconnectedSpace x y⟩

open IsDedekindDomain

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]

lemma order_nonnegative_iff (hN : X.IsNormal) {x : X} (hx : coheight x = 1)
    {a : X.functionField} (ha : a ≠ 0) :
    0 ≤ Scheme.ord a x ↔ a ∈ (algebraMap (X.presheaf.stalk x) X.functionField).range := by
  let := stalk_isDVR hN hx
  let m := IsDiscreteValuationRing.maximalIdeal (X.presheaf.stalk x)
  rw [Scheme.le_ord_iff hx ha, normalizedOrder X x hx]
  change 1 ≤ (m.valuation X.functionField a)⁻¹ ↔ _
  rw [one_le_inv₀ ((m.valuation X.functionField).pos_iff.mpr ha)]
  constructor
  · intro h
    apply HeightOneSpectrum.mem_integers_of_valuation_le_one
    intro v
    have hv : v = m := HeightOneSpectrum.ext (IsLocalRing.eq_maximalIdeal v.isMaximal)
    rwa [hv]
  · rintro ⟨r, rfl⟩
    exact m.valuation_le_one r


open AdvCommAlg.Normality (atPrimeToFractionField atPrimeToFractionField_algebraMap)

private lemma local_image {A K B : Type u} [CommRing A] [IsDomain A]
    [Field K] [Algebra A K] [IsFractionRing A K] [CommRing B] [Algebra A B]
    (p : PrimeSpectrum A) [IsLocalization.AtPrime B p.asIdeal]
    (i : B →+* K) (hi : ∀ b, i (algebraMap A B b) = algebraMap A K b) :
    i.range ≤ (atPrimeToFractionField A K p).range := by
  let e := IsLocalization.algEquiv p.asIdeal.primeCompl B (Localization.AtPrime p.asIdeal)
  have he : i = (atPrimeToFractionField A K p).comp e.toRingHom := by
    apply IsLocalization.ringHom_ext p.asIdeal.primeCompl
    ext b
    change i (algebraMap A B b) = atPrimeToFractionField A K p (e (algebraMap A B b))
    rw [hi, e.commutes, atPrimeToFractionField_algebraMap]
  rintro _ ⟨r, rfl⟩
  exact ⟨e r, (DFunLike.congr_fun he r).symm⟩

set_option backward.isDefEq.respectTransparency false in
lemma regular_on_affine (hN : X.IsNormal) {U : X.Opens} (hU : IsAffineOpen U)
    [Nonempty U] {a : X.functionField} (ha : a ≠ 0)
    (h : ∀ x : U, coheight x.1 = 1 → 0 ≤ Scheme.ord a x.1) :
    ∃ r : Γ(X, U), X.germToFunctionField U r = a := by
  let A := Γ(X, U)
  let : IsDomain A := IsIntegral.component_integral U
  let : IsNoetherianRing A := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  let := functionField_isFractionRing_of_isAffineOpen X U hU
  change a ∈ (algebraMap A X.functionField).range
  by_cases hd : 0 < ringKrullDim A
  · have hu (p : PrimeSpectrum A) : hU.fromSpec p ∈ U := by
      change hU.fromSpec p ∈ (U : Set X)
      rw [← hU.range_fromSpec]
      exact ⟨p, rfl⟩
    have hn : AdvCommAlg.Normality.IsNormal A := by
      intro p
      let := (hN (hU.fromSpec p)).2
      let := X.presheaf.algebra_section_stalk (show U from ⟨_, hu p⟩)
      let := hU.isLocalization_stalk' p (hu p)
      let e := IsLocalization.algEquiv p.asIdeal.primeCompl
        (X.presheaf.stalk (hU.fromSpec p)) (Localization.AtPrime p.asIdeal)
      exact ⟨inferInstance, IsIntegrallyClosed.of_equiv e.toRingEquiv⟩
    rw [RegDepth.heightOne_intersection_eq A X.functionField hn hd]
    simp only [Subring.mem_iInf]
    intro p hp
    let := X.presheaf.algebra_section_stalk (show U from ⟨_, hu p⟩)
    let := hU.isLocalization_stalk' p (hu p)
    have hx := (affine_prime_height hU p).symm.trans hp
    exact local_image p (algebraMap (X.presheaf.stalk (hU.fromSpec p)) X.functionField)
      (X.algebraMap_germ_eq_germToFunctionField (hu p))
      ((order_nonnegative_iff hN hx ha).mp (h ⟨_, hu p⟩ hx))
  · have : Ring.KrullDimLE 0 A := Ring.krullDimLE_iff.mpr (by simpa using le_of_not_gt hd)
    exact IsFractionRing.surjective_iff_isField.mpr Ring.KrullDimLE.isField_of_isDomain a

theorem sectionCriterion : Specs.GeoVolumeTwo.Divisors.sectionCriterion.{u} := by
  intro X _ _ hN w hw D U a
  constructor
  · rintro ⟨s, hs⟩
    by_cases ha : a = 0
    · exact Or.inl ha
    right
    intro x hx
    obtain ⟨V, hxV, f, hf⟩ := exists_equation D x.1
    have hm : InFractionalStalk D x.1 a := hs x ▸ s.property x
    obtain ⟨r, hr⟩ := hm f (hf ⟨_, hxV⟩).symm
    rw [hw D V f hf ⟨_, hxV⟩, ← Scheme.ord_mul ha f.ne_zero,
      order_nonnegative_iff hN hx (mul_ne_zero ha f.ne_zero)]
    refine ⟨r, ?_⟩
    rw [hr, mul_comm _ f.val, ← mul_assoc, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, one_mul]
  · intro h
    rcases h with ha | h
    · subst a
      exact ⟨0, fun _ => rfl⟩
    by_cases ha : a = 0
    · subst a
      exact ⟨0, fun _ => rfl⟩
    have hm : ∀ x : U, InFractionalStalk D x.1 a := by
      intro x
      obtain ⟨V, hxV, f, hf⟩ := exists_equation D x.1
      obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hsub⟩ :=
        X.isBasis_affineOpens.exists_subset_of_mem_open
          (show x.1 ∈ U ⊓ V from ⟨x.2, hxV⟩) (U ⊓ V).isOpen
      have : Nonempty W := ⟨⟨x.1, hxW⟩⟩
      have hreg : ∀ y : W, coheight y.1 = 1 → 0 ≤ Scheme.ord (a * f.val) y.1 := by
        intro y hy
        rw [Scheme.ord_mul ha f.ne_zero, ← hw D V f hf ⟨_, (hsub y.2).2⟩]
        exact h ⟨_, (hsub y.2).1⟩ hy
      obtain ⟨r, hr⟩ := regular_on_affine hN hW (mul_ne_zero ha f.ne_zero) hreg
      have hs := fractional_stalk_of_representative D x.1 f (hf ⟨_, hxV⟩).symm
        (X.presheaf.germ W x.1 hxW r)
      rw [X.algebraMap_germ_eq_germToFunctionField hxW, hr, mul_comm a,
        ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul] at hs
      exact hs
    exact ⟨⟨⟨fun _ => a, IsLocallyConstant.const a⟩, hm⟩, fun _ => rfl⟩

end GeoVolumeTwo.Divisors
