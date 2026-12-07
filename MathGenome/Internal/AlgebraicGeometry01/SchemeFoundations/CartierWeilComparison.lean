import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.CartierWeilComparison
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierAndWeilDivisors
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierPicard
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.NormalSchemes
import Mathlib.RingTheory.Ideal.UFD
import Mathlib.RingTheory.KrullDimension.Zero
import MathGenome.Internal.AdvancedCommutativeAlgebra.AdvCommAlg.Normality.DimensionOneDVR
import MathGenome.Internal.AdvancedCommutativeAlgebra.AdvCommAlg.Normality.HeightOneIntersection

open AlgebraicGeometry CategoryTheory Order TopologicalSpace

universe u

namespace SchemeFoundations.CartierWeilComparison

open DivisorSpecs CartierWeilSpecs
open AdvCommAlg.Normality (dimension_one_dvr_equivalences heightOne_intersection
  atPrimeToFractionField atPrimeToFractionField_algebraMap)
open CartierAndWeilDivisors (exists_equation principalWeil principalWeilLocallyFinite)

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]

lemma stalk_isDVR (hN : X.IsNormal) {x : X} (hx : coheight x = 1) :
    IsDiscreteValuationRing (X.presheaf.stalk x) := by
  have h := dimension_one_dvr_equivalences (X.presheaf.stalk x)
    (by rw [ringKrullDim_stalk_eq_coheight, hx]; rfl)
  exact h.2.mp (h.1.mp (hN x).2)

theorem heightOneDVR : HeightOneDVR.{u} :=
  fun _ _ _ hN _ hx ↦ stalk_isDVR hN hx

private lemma ord_one (x : X) : Scheme.ord (1 : X.functionField) x = 0 := by
  have h := Scheme.ord_mul (x := x)
    (one_ne_zero : (1 : X.functionField) ≠ 0) one_ne_zero
  rw [mul_one] at h
  omega

private lemma ord_stalkUnit (x : X) (a : (X.presheaf.stalk x)ˣ) :
    Scheme.ord (algebraMap (X.presheaf.stalk x) X.functionField a) x = 0 := by
  by_cases hx : coheight x = 1
  · letI := krullDimLE_of_coheight_le hx.le
    have ha := a.isUnit.map (algebraMap (X.presheaf.stalk x) X.functionField)
    exact (Scheme.ord_eq_iff hx ha.ne_zero).mpr (Ring.ordFrac_of_isUnit a.isUnit)
  · exact Scheme.ord_eq_zero_of_coheight_neq_one hx _

private def unitOrder (x : X) : X.functionFieldˣ →* Multiplicative ℤ where
  toFun f := Multiplicative.ofAdd (Scheme.ord f.val x)
  map_one' := congrArg Multiplicative.ofAdd (ord_one x)
  map_mul' f g := congrArg Multiplicative.ofAdd (Scheme.ord_mul f.ne_zero g.ne_zero)

private def fiberOrder (x : X) : CartierFiber X x →* Multiplicative ℤ :=
  QuotientGroup.lift (localUnits X x) (unitOrder x) (by
    rintro _ ⟨a, rfl⟩
    exact congrArg Multiplicative.ofAdd (ord_stalkUnit x a))

@[simp] private lemma fiberOrder_equation (x : X) (f : X.functionFieldˣ) :
    (fiberOrder x (equationClass x f)).toAdd = Scheme.ord f.val x := rfl

private def coefficient (D : CartierDiv X) (x : X) : ℤ :=
  (fiberOrder x (D.toMul.val ⟨x, trivial⟩)).toAdd

private lemma coefficient_equation {D : CartierDiv X} {U : X.Opens} {f : X.functionFieldˣ}
    (h : HasEquation D U f) (x : U) : coefficient D x.1 = Scheme.ord f.val x.1 := by
  unfold coefficient
  rw [h x, fiberOrder_equation]

/-- Send a Cartier divisor to the locally finite cycle of orders of its local equations. -/
def toWeil (X : Scheme.{u}) [IsIntegral X] [IsLocallyNoetherian X] :
    CartierDiv X →+ WeilDiv X where
  toFun D := ⟨⟨coefficient D, Set.subset_univ _, fun x _ ↦ by
    obtain ⟨U, hx, f, hf⟩ := exists_equation D x
    obtain ⟨V, hV, hfin⟩ := principalWeilLocallyFinite X f x
    refine ⟨(U : Set X) ∩ V, Filter.inter_mem (U.isOpen.mem_nhds hx) hV, hfin.subset ?_⟩
    rintro y ⟨⟨hy, hyV⟩, hDy⟩
    refine ⟨hyV, ?_⟩
    change coefficient D y ≠ 0 at hDy
    rwa [coefficient_equation hf ⟨y, hy⟩] at hDy⟩, fun x hx ↦ by
    obtain ⟨U, hxU, f, hf⟩ := exists_equation D x
    by_contra h
    exact hx ((coefficient_equation hf ⟨x, hxU⟩).trans
      (Scheme.ord_eq_zero_of_coheight_neq_one h _))⟩
  map_zero' := by
    apply Subtype.ext
    ext x
    change (fiberOrder x 1).toAdd = 0
    rw [map_one]
    rfl
  map_add' D E := by
    apply Subtype.ext
    ext x
    change (fiberOrder x (D.toMul.val ⟨x, trivial⟩ * E.toMul.val ⟨x, trivial⟩)).toAdd =
      (fiberOrder x (D.toMul.val ⟨x, trivial⟩)).toAdd +
        (fiberOrder x (E.toMul.val ⟨x, trivial⟩)).toAdd
    rw [map_mul]
    rfl

theorem toWeil_equation {D : CartierDiv X} {U : X.Opens} {f : X.functionFieldˣ}
    (h : HasEquation D U f) (x : U) :
    weilCoefficient (toWeil X D) x.1 = Scheme.ord f.val x.1 :=
  coefficient_equation h x

@[simp] theorem toWeil_principal (f : Additive X.functionFieldˣ) :
    toWeil X (principalCartierHom X f) = principalWeil X f := by
  apply Subtype.ext
  ext x
  exact fiberOrder_equation x f.toMul

private lemma exists_stalkUnit_of_ord_zero (hN : X.IsNormal) {x : X}
    (hx : coheight x = 1) {f : X.functionFieldˣ} (hf : Scheme.ord f.val x = 0) :
    ∃ a : (X.presheaf.stalk x)ˣ, algebraMap (X.presheaf.stalk x) X.functionField a = f.val := by
  letI := stalk_isDVR hN hx
  have hord : X.ordHom x hx f.val = 1 := (Scheme.ord_eq_iff hx f.ne_zero).mp hf
  have hker : f.val ∈ MonoidHom.mker (Ring.ordFrac (X.presheaf.stalk x)) := hord
  rw [Ring.mker_ordFrac_eq_isUnitSubmonoid] at hker
  obtain ⟨a, ha, haf⟩ := hker
  exact ⟨ha.unit, haf⟩

private lemma affine_prime_height {U : X.Opens} (hU : IsAffineOpen U)
    (p : PrimeSpectrum Γ(X, U)) :
    p.asIdeal.height = coheight (hU.fromSpec p) := by
  exact (idealHeight_eq_coheight Γ(X, U) p).trans
    (coheight_eq_of_isOpenImmersion (x := (show Spec Γ(X, U) from p)) hU.fromSpec).symm

/-- Use the height-one intersection inside the common function field of the affine chart. -/
private lemma mem_affine_sections_of_orders_zero (hN : X.IsNormal) {U : X.Opens} (hU : IsAffineOpen U)
    [Nonempty U] (f : X.functionFieldˣ)
    (hf : ∀ x : U, Scheme.ord f.val x.1 = 0) :
    f.val ∈ (algebraMap Γ(X, U) X.functionField).range := by
  let A := Γ(X, U)
  letI : IsDomain A := IsIntegral.component_integral U
  letI : IsNoetherianRing A := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  letI := functionField_isFractionRing_of_isAffineOpen X U hU
  let y (p : PrimeSpectrum A) : U := ⟨hU.fromSpec p, by
    change hU.fromSpec p ∈ (U : Set X)
    rw [← hU.range_fromSpec]
    exact ⟨p, rfl⟩⟩
  letI (p : PrimeSpectrum A) : Algebra A (X.presheaf.stalk (y p).1) :=
    X.presheaf.algebra_section_stalk (y p)
  let e (p : PrimeSpectrum A) :
      Localization.AtPrime p.asIdeal ≃ₐ[A] (X.presheaf.stalk (y p).1) := by
    letI := hU.isLocalization_stalk' p (y p).2
    exact IsLocalization.algEquiv p.asIdeal.primeCompl _ _
  have hnormal : AdvCommAlg.Normality.IsNormal A := by
    intro p
    letI := (hN (y p).1).2
    exact ⟨inferInstance, IsIntegrallyClosed.of_equiv (e p).symm.toRingEquiv⟩
  by_cases hdim : 0 < ringKrullDim A
  · rw [heightOne_intersection A X.functionField hnormal hdim]
    simp only [Subring.mem_iInf, RingHom.mem_range]
    intro p hp
    have hp' : coheight (y p).1 = 1 := (affine_prime_height hU p).symm.trans hp
    obtain ⟨a, ha⟩ := exists_stalkUnit_of_ord_zero hN hp' (hf (y p))
    refine ⟨(e p).symm a.val, ?_⟩
    have hmaps : atPrimeToFractionField A X.functionField p =
        (algebraMap (X.presheaf.stalk (y p).1) X.functionField).comp (e p).toRingHom := by
      apply IsLocalization.ringHom_ext p.asIdeal.primeCompl
      ext b
      simp only [RingHom.comp_apply, atPrimeToFractionField_algebraMap]
      change algebraMap A X.functionField b =
        algebraMap (X.presheaf.stalk (y p).1) X.functionField
          (e p (algebraMap A (Localization.AtPrime p.asIdeal) b))
      rw [AlgEquiv.commutes]
      exact (X.algebraMap_germ_eq_germToFunctionField (y p).2 b).symm
    rw [hmaps, RingHom.comp_apply]
    change algebraMap (X.presheaf.stalk (y p).1) X.functionField (e p ((e p).symm a.val)) = _
    rwa [AlgEquiv.apply_symm_apply]
  · letI : Ring.KrullDimLE 0 A := Ring.krullDimLE_iff.mpr (by simpa using le_of_not_gt hdim)
    exact IsFractionRing.surjective_iff_isField.mpr Ring.KrullDimLE.isField_of_isDomain f.val

private lemma equationClass_one_of_ord_zero (hN : X.IsNormal)
    {U : X.Opens} {x : X} (hx : x ∈ U)
    {f : X.functionFieldˣ} (hf : ∀ y : U, Scheme.ord f.val y.1 = 0) :
    equationClass x f = 1 := by
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hx U.isOpen
  letI : Nonempty V := ⟨⟨x, hxV⟩⟩
  have hf' : ∀ y : V, Scheme.ord f.val y.1 = 0 := fun y ↦ hf ⟨y.1, hVU y.2⟩
  have hi' : ∀ y : V, Scheme.ord (f⁻¹).val y.1 = 0 := by
    intro y
    have h := Scheme.ord_mul (x := y.1) f.ne_zero (f⁻¹).ne_zero
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one, ord_one, hf' y, zero_add] at h
    exact h.symm
  obtain ⟨a, ha⟩ := mem_affine_sections_of_orders_zero hN hV f hf'
  obtain ⟨b, hb⟩ := mem_affine_sections_of_orders_zero hN hV f⁻¹ hi'
  change X.germToFunctionField V a = f.val at ha
  change X.germToFunctionField V b = (f⁻¹).val at hb
  let ax := X.presheaf.germ V x hxV a
  let bx := X.presheaf.germ V x hxV b
  have ha' : algebraMap (X.presheaf.stalk x) X.functionField ax = f.val :=
    (X.algebraMap_germ_eq_germToFunctionField hxV a).trans ha
  have hb' : algebraMap (X.presheaf.stalk x) X.functionField bx = (f⁻¹).val :=
    (X.algebraMap_germ_eq_germToFunctionField hxV b).trans hb
  have hab : ax * bx = 1 := by
    apply IsFractionRing.injective (X.presheaf.stalk x) X.functionField
    rw [map_mul, ha', hb', map_one, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hunit : IsUnit ax := isUnit_iff_exists_inv.mpr ⟨bx, hab⟩
  exact (QuotientGroup.eq_one_iff (N := localUnits X x) f).mpr
    ⟨hunit.unit, Units.ext ha'⟩

private lemma equationClass_eq_of_ord_eq (hN : X.IsNormal)
    {U : X.Opens} {x : X} (hx : x ∈ U) {f g : X.functionFieldˣ}
    (h : ∀ y : U, Scheme.ord f.val y.1 = Scheme.ord g.val y.1) :
    equationClass x f = equationClass x g := by
  apply div_eq_one.mp
  refine (map_div (equationClass x) f g).symm.trans ?_
  apply equationClass_one_of_ord_zero hN hx
  intro y
  have hm := Scheme.ord_mul (x := y.1) (f / g).ne_zero g.ne_zero
  rw [← Units.val_mul, div_mul_cancel, h y] at hm
  omega

theorem toWeil_injective (hN : X.IsNormal) : Function.Injective (toWeil X) := by
  apply (injective_iff_map_eq_zero (toWeil X)).mpr
  intro D hD
  apply Subtype.ext
  funext x
  obtain ⟨U, hx, f, hf⟩ := exists_equation D x.1
  refine (hf ⟨x.1, hx⟩).trans (equationClass_one_of_ord_zero hN hx ?_)
  intro y
  rw [← toWeil_equation hf y, hD]
  rfl

section PrimeEquations

variable {U : X.Opens} (hU : IsAffineOpen U) {x : U}

private lemma affine_primeOf_height (y : U) :
    (hU.primeIdealOf y).asIdeal.height = coheight y.1 :=
  (affine_prime_height hU _).trans (congrArg coheight (hU.fromSpec_primeIdealOf y))

private lemma affine_primeOf_injective : Function.Injective hU.primeIdealOf := by
  intro a b hab
  exact Subtype.ext ((hU.fromSpec_primeIdealOf a).symm.trans
    ((congrArg hU.fromSpec hab).trans (hU.fromSpec_primeIdealOf b)))

private lemma affine_primeOf_le {y : U} (hy : y.1 ⤳ x.1) :
    (hU.primeIdealOf y).asIdeal ≤ (hU.primeIdealOf x).asIdeal := by
  apply (PrimeSpectrum.asIdeal_le_asIdeal ..).mpr
  apply (PrimeSpectrum.le_iff_specializes ..).mpr
  exact (Topology.IsInducing.subtypeVal.specializes_iff.mp hy).map hU.isoSpec.hom.continuous

/-- The extension of the prime of a generalization to the stalk is the contraction of
the maximal ideal at that generalization. -/
private lemma map_affine_primeOf_eq_comap {y : U} (hy : y.1 ⤳ x.1) :
    Ideal.map (X.presheaf.germ U x.1 x.2).hom (hU.primeIdealOf y).asIdeal =
      Ideal.comap (X.presheaf.stalkSpecializes hy).hom
        (IsLocalRing.maximalIdeal (X.presheaf.stalk y.1)) := by
  letI := X.presheaf.algebra_section_stalk x
  letI := hU.isLocalization_stalk x
  let J := Ideal.comap (X.presheaf.stalkSpecializes hy).hom
    (IsLocalRing.maximalIdeal (X.presheaf.stalk y.1))
  have hJ : J.under Γ(X, U) = (hU.primeIdealOf y).asIdeal := by
    rw [hU.primeIdealOf_eq_map_closedPoint]
    change (J.comap (X.presheaf.germ U x.1 x.2).hom) =
      Ideal.comap (X.presheaf.germ U y.1 y.2).hom
        (IsLocalRing.maximalIdeal (X.presheaf.stalk y.1))
    rw [Ideal.comap_comap, ← CommRingCat.hom_comp, TopCat.Presheaf.germ_stalkSpecializes]
  change Ideal.map (algebraMap Γ(X, U) (X.presheaf.stalk x.1)) _ = J
  rw [← hJ]
  exact IsLocalization.map_under (hU.primeIdealOf x).asIdeal.primeCompl _ J

private lemma map_affine_primeOf_height {y : U} (hy : y.1 ⤳ x.1) :
    (Ideal.map (X.presheaf.germ U x.1 x.2).hom (hU.primeIdealOf y).asIdeal).height =
      coheight y.1 := by
  letI := X.presheaf.algebra_section_stalk x
  letI := hU.isLocalization_stalk x
  let p := (hU.primeIdealOf y).asIdeal
  let q := (hU.primeIdealOf x).asIdeal
  let J := p.map (algebraMap Γ(X, U) (X.presheaf.stalk x.1))
  change J.height = _
  rw [← IsLocalization.height_under q.primeCompl,
    Ideal.under_map_of_isLocalizationAtPrime q (affine_primeOf_le hU hy)]
  exact affine_primeOf_height hU y

private lemma stalkSpecializes_comp_toField {z x : X} (hz : z ⤳ x)
    (a : X.presheaf.stalk x) :
    algebraMap (X.presheaf.stalk z) X.functionField (X.presheaf.stalkSpecializes hz a) =
      algebraMap (X.presheaf.stalk x) X.functionField a := by
  change ((X.presheaf.stalkSpecializes hz ≫ X.presheaf.stalkSpecializes
    ((genericPoint_spec X).specializes (Set.mem_univ z))) : _) a = _
  rw [TopCat.Presheaf.stalkSpecializes_comp]
  rfl

open Classical in
/-- A generator in the factorial stalk has order one at its own prime and order zero
at the other height-one primes of that stalk. -/
private lemma exists_prime_equation (hN : X.IsNormal) (hfac : LocallyFactorial X)
    {x y : X} (hy : y ⤳ x) (hy₁ : coheight y = 1) :
    ∃ f : X.functionFieldˣ, ∀ z : X, z ⤳ x → coheight z = 1 →
      Scheme.ord f.val z = if z = y then 1 else 0 := by
  classical
  obtain ⟨_, ⟨U, hU, rfl⟩, hx, _⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  let x' : U := ⟨x, hx⟩
  let y' : U := ⟨y, hy.mem_open U.isOpen hx⟩
  let g := (X.presheaf.germ U x hx).hom
  let P := (hU.primeIdealOf y').asIdeal.map g
  have hP : P.height = 1 := (map_affine_primeOf_height hU (x := x') (y := y') hy).trans hy₁
  haveI : P.IsPrime := by
    rw [show P = _ from map_affine_primeOf_eq_comap hU (x := x') (y := y') hy]
    exact Ideal.IsPrime.comap _
  letI := hfac x
  obtain ⟨a, ha⟩ := UniqueFactorizationMonoid.isPrincipal_of_height_eq_one hP
  change P = Ideal.span {a} at ha
  have ha0 : a ≠ 0 := by
    intro e
    exact P.ne_bot_of_height_eq_one hP (by rw [ha, e, Ideal.span_singleton_zero])
  let f : X.functionFieldˣ := Units.mk0 (algebraMap (X.presheaf.stalk x) X.functionField a)
    (fun e ↦ ha0 ((IsFractionRing.injective _ _) (e.trans (map_zero _).symm)))
  refine ⟨f, fun z hz hz₁ ↦ ?_⟩
  let z' : U := ⟨z, hz.mem_open U.isOpen hx⟩
  let Q := (hU.primeIdealOf z').asIdeal.map g
  let φ := (X.presheaf.stalkSpecializes hz).hom
  have hQ : Q = Ideal.comap φ (IsLocalRing.maximalIdeal (X.presheaf.stalk z)) :=
    map_affine_primeOf_eq_comap hU (x := x') (y := z') hz
  have hφ : φ.comp g = (X.presheaf.germ U z z'.2).hom := by
    rw [← CommRingCat.hom_comp, TopCat.Presheaf.germ_stalkSpecializes]
  have hf : f.val = algebraMap (X.presheaf.stalk z) X.functionField (φ a) :=
    (stalkSpecializes_comp_toField hz a).symm
  letI := stalk_isDVR hN hz₁
  by_cases hzy : z = y
  · have hgen : IsLocalRing.maximalIdeal (X.presheaf.stalk z) = Ideal.span {φ a} := by
      have hmap := congrArg (Ideal.map φ) ha
      rw [Ideal.map_map, hφ, Ideal.map_span, Set.image_singleton] at hmap
      have htarget : Ideal.map (X.presheaf.germ U z z'.2).hom (hU.primeIdealOf z').asIdeal =
          IsLocalRing.maximalIdeal (X.presheaf.stalk z) := by
        letI := X.presheaf.algebra_section_stalk z'
        letI := hU.isLocalization_stalk z'
        exact IsLocalization.AtPrime.map_eq_maximalIdeal _ _
      have he : (hU.primeIdealOf y').asIdeal = (hU.primeIdealOf z').asIdeal :=
        congrArg (fun v : U ↦ (hU.primeIdealOf v).asIdeal) (Subtype.ext hzy.symm)
      rw [he] at hmap
      exact htarget.symm.trans hmap
    have hirr := (IsDiscreteValuationRing.irreducible_iff_uniformizer (φ a)).mpr hgen
    rw [ite_eq_left hzy, Scheme.ord_eq_iff hz₁ f.ne_zero, hf]
    exact Ring.ordFrac_irreducible hirr
  · have haQ : a ∉ Q := by
      intro hmem
      have hle : P ≤ Q := by
        rw [ha, Ideal.span_singleton_le_iff_mem]
        exact hmem
      have hQ₁ : Q.height = 1 := (map_affine_primeOf_height hU (x := x') (y := z') hz).trans hz₁
      haveI : P.FiniteHeight := ⟨Or.inr (by rw [hP]; simp)⟩
      have heq := P.eq_of_le_of_height_le hle (hQ₁.trans hP.symm).le
      letI := X.presheaf.algebra_section_stalk x'
      letI := hU.isLocalization_stalk x'
      have hcontr := congrArg (fun J : Ideal (X.presheaf.stalk x) ↦ J.under Γ(X, U)) heq
      change ((hU.primeIdealOf y').asIdeal.map
        (algebraMap Γ(X, U) (X.presheaf.stalk x))).under Γ(X, U) =
        ((hU.primeIdealOf z').asIdeal.map
          (algebraMap Γ(X, U) (X.presheaf.stalk x))).under Γ(X, U) at hcontr
      rw [Ideal.under_map_of_isLocalizationAtPrime _ (affine_primeOf_le hU (x := x') (y := y') hy),
        Ideal.under_map_of_isLocalizationAtPrime _ (affine_primeOf_le hU (x := x') (y := z') hz)] at hcontr
      exact hzy (congrArg Subtype.val (affine_primeOf_injective hU (PrimeSpectrum.ext hcontr))).symm
    have hunit : IsUnit (φ a) := by
      by_contra hn
      apply haQ
      rw [hQ]
      change φ a ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk z)
      simpa only [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] using hn
    rw [ite_eq_right hzy, Scheme.ord_eq_iff hz₁ f.ne_zero, hf]
    exact Ring.ordFrac_of_isUnit hunit

end PrimeEquations

private def orderHom (x : X) : Additive X.functionFieldˣ →+ ℤ :=
  (unitOrder x).toAdditive

private lemma exists_equation_on_generalizations (hN : X.IsNormal) (hfac : LocallyFactorial X)
    (W : WeilDiv X) (x : X) :
    ∃ f : X.functionFieldˣ, ∀ z : X, z ⤳ x → Scheme.ord f.val z = weilCoefficient W z := by
  classical
  obtain ⟨N, hNmem, hfinite⟩ := W.val.supportLocallyFiniteWithinDomain x (Set.mem_univ x)
  obtain ⟨V, hVN, hVopen, hxV⟩ := mem_nhds_iff.mp hNmem
  let T := {y ∈ N ∩ W.val.support | y ⤳ x}
  have hT : T.Finite := hfinite.subset (fun _ h ↦ h.1)
  have hT₁ (y : T) : coheight y.1 = 1 :=
    W.property y.2.1.2
  let g (y : T) := (exists_prime_equation hN hfac y.2.2 (hT₁ y)).choose
  have hg (y : T) (z : X) (hz : z ⤳ x) (hz₁ : coheight z = 1) :
      orderHom z (Additive.ofMul (g y)) = if z = y.1 then 1 else 0 :=
    (exists_prime_equation hN hfac y.2.2 (hT₁ y)).choose_spec z hz hz₁
  letI : Fintype T := hT.fintype
  let a : Additive X.functionFieldˣ :=
    ∑ y : T, weilCoefficient W y.1 • Additive.ofMul (g y)
  refine ⟨a.toMul, fun z hz ↦ ?_⟩
  by_cases hz₁ : coheight z = 1
  · change orderHom z a = weilCoefficient W z
    simp only [a, map_sum, map_zsmul, hg _ z hz hz₁]
    by_cases hW : weilCoefficient W z = 0
    · rw [hW]
      apply Finset.sum_eq_zero
      intro y _
      have hne : z ≠ y.1 := by
        intro h
        have hyW : weilCoefficient W y.1 ≠ 0 := y.2.1.2
        exact hyW (h ▸ hW)
      simp [hne]
    · have hzT : z ∈ T := ⟨⟨hVN (hz.mem_open hVopen hxV), hW⟩, hz⟩
      rw [Finset.sum_eq_single_of_mem (⟨z, hzT⟩ : T) (Finset.mem_univ _) ?_]
      · simp
      · intro y _ hy
        have hne : z ≠ y.1 := fun h ↦ hy (Subtype.ext h.symm)
        simp [hne]
  · rw [Scheme.ord_eq_zero_of_coheight_neq_one hz₁]
    exact (not_not.mp fun h ↦ hz₁ (W.property h)).symm

/-- The difference with the candidate principal divisor has locally finite support.
The closures of its finitely many nearby support points can be removed around the given point. -/
private lemma exists_weil_equation (hN : X.IsNormal) (hfac : LocallyFactorial X)
    (W : WeilDiv X) (x : X) :
    ∃ (U : X.Opens), x ∈ U ∧ ∃ f : X.functionFieldˣ,
      ∀ y : U, Scheme.ord f.val y.1 = weilCoefficient W y.1 := by
  obtain ⟨f, hf⟩ := exists_equation_on_generalizations hN hfac W x
  let B := W - principalWeil X (Additive.ofMul f)
  have hB (y : X) : weilCoefficient B y = weilCoefficient W y - Scheme.ord f.val y := rfl
  obtain ⟨N, hNmem, hfinite⟩ := B.val.supportLocallyFiniteWithinDomain x (Set.mem_univ x)
  have havoid : (⋂ y ∈ N ∩ B.val.support, (closure ({y} : Set X))ᶜ) ∈ nhds x := by
    apply (Filter.biInter_mem hfinite).mpr
    intro y hy
    apply isClosed_closure.isOpen_compl.mem_nhds
    intro hxy
    have h := hf y (specializes_iff_mem_closure.mpr hxy)
    exact hy.2 (by change weilCoefficient B y = 0; rw [hB, h, sub_self])
  obtain ⟨U, hU, ho, hx⟩ := mem_nhds_iff.mp (Filter.inter_mem hNmem havoid)
  refine ⟨⟨U, ho⟩, hx, f, fun y ↦ ?_⟩
  have hy := hU y.2
  have hz : weilCoefficient B y.1 = 0 := by
    by_contra hne
    have hm : y.1 ∈ N ∩ B.val.support := ⟨hy.1, hne⟩
    have hh := Set.mem_iInter₂.mp hy.2 y.1 hm
    exact hh (subset_closure (Set.mem_singleton _))
  exact (sub_eq_zero.mp ((hB y.1).symm.trans hz)).symm

theorem toWeil_surjective (hN : X.IsNormal) (hfac : LocallyFactorial X) :
    Function.Surjective (toWeil X) := by
  intro W
  choose U hU f hf using exists_weil_equation hN hfac W
  have he (x y : X) (hy : y ∈ U x) : equationClass y (f y) = equationClass y (f x) := by
    apply equationClass_eq_of_ord_eq hN (U := U y ⊓ U x) ⟨hU y, hy⟩
    intro z
    exact (hf y ⟨z.1, z.2.1⟩).trans (hf x ⟨z.1, z.2.2⟩).symm
  let D : CartierDiv X := Additive.ofMul ⟨fun x ↦ equationClass x.1 (f x.1),
    fun x ↦ ⟨U x.1, hU x.1, homOfLE le_top, f x.1, fun y ↦ he x.1 y.1 y.2⟩⟩
  refine ⟨D, Subtype.ext ?_⟩
  ext x
  have h : HasEquation D (U x) (f x) := fun y ↦ he x y.1 y.2
  exact (toWeil_equation h ⟨x, hU x⟩).trans (hf x ⟨x, hU x⟩)

open LineBundleSpecs in
theorem comparison : Comparison.{u} := by
  intro X _ _ hN
  refine ⟨toWeil X, fun _ _ _ h x ↦ toWeil_equation h x, fun f x ↦ ?_,
    toWeil_injective hN, fun h ↦ ⟨toWeil_injective hN, toWeil_surjective hN h⟩, ?_⟩
  · rw [toWeil_principal]
    rfl
  refine ⟨LineBundles.picCommGroup X, fun _ ↦ rfl, fun _ _ _ ↦ rfl, ?_⟩
  let q : WeilDiv X →+ WeilClassGroup X := QuotientAddGroup.mk' (PrincipalWeil X)
  let t := q.comp (toWeil X)
  have ht : t.ker = (principalCartierHom X).range := by
    ext D
    rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_range]
    change (QuotientAddGroup.mk (s := PrincipalWeil X) (toWeil X D) : WeilClassGroup X) = 0 ↔ _
    rw [QuotientAddGroup.eq_zero_iff]
    obtain ⟨p, hp, hpr⟩ := CartierAndWeilDivisors.principalWeilComparison X
    have hsame : p = principalWeil X := by
      apply AddMonoidHom.ext
      intro f
      apply Subtype.ext
      ext x
      exact hp f.toMul x
    rw [hsame] at hpr
    rw [← hpr, AddMonoidHom.mem_range]
    exact ⟨fun ⟨f, hf⟩ ↦ ⟨f, toWeil_injective hN ((toWeil_principal f).trans hf)⟩,
      fun ⟨f, hf⟩ ↦ ⟨f, (toWeil_principal f).symm.trans (congrArg (toWeil X) hf)⟩⟩
  letI : (principalCartierHom X).range.Normal := ht ▸ (inferInstance : t.ker.Normal)
  let e := (CartierPicard.classGroupIso X).symm.trans
    (QuotientAddGroup.quotientAddEquivOfEq ht.symm)
  let c := (QuotientAddGroup.kerLift t).comp e.toAddMonoidHom
  have hc (D : CartierDiv X) : c (CartierPicard.toPic X D) = q (toWeil X D) := by
    rw [← CartierPicard.classGroupIso_mk]
    change QuotientAddGroup.kerLift t
      ((QuotientAddGroup.quotientAddEquivOfEq ht.symm)
        ((CartierPicard.classGroupIso X).symm (CartierPicard.classGroupIso X
          (QuotientAddGroup.mk (s := (principalCartierHom X).range) D)))) = _
    rw [AddEquiv.symm_apply_apply, QuotientAddGroup.quotientAddEquivOfEq_mk,
      QuotientAddGroup.kerLift_mk]
    rfl
  have hinj : Function.Injective c := (QuotientAddGroup.kerLift_injective t).comp e.injective
  refine ⟨c, fun D h ↦ (congrArg c (CartierPicard.toPic_apply D h).symm).trans (hc D),
    hinj, fun h ↦ ⟨hinj, ?_⟩⟩
  intro C
  obtain ⟨W, hW⟩ := QuotientAddGroup.mk'_surjective (PrincipalWeil X) C
  obtain ⟨D, hD⟩ := toWeil_surjective hN h W
  exact ⟨CartierPicard.toPic X D, (hc D).trans ((congrArg q hD).trans hW)⟩

end

end SchemeFoundations.CartierWeilComparison
