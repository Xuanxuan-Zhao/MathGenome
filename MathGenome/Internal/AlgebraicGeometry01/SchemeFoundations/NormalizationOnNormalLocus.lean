import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.NormalizationOnNormalLocus
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.NormalizationAffineComparison
import Mathlib.RingTheory.Support

open AlgebraicGeometry CategoryTheory Opposite

namespace SchemeFoundations.NormalizationOnNormalLocus

open IntegralSchemeNormalization NormalizationAffineComparison

universe u

/-- If the local ring at a prime is integrally closed, its localization kills the
quotient of the normalization by the original ring. One element outside the
prime then annihilates the entire quotient, by finiteness. -/
private theorem exists_common_denominator (A P K : Type u) [CommRing A] [CommRing P]
    [Field K] [Algebra A P] [Algebra A K] [Algebra P K] [IsScalarTower A P K]
    [IsFractionRing P K] [IsIntegrallyClosed P] (p : PrimeSpectrum A)
    [IsLocalization.AtPrime P p.asIdeal] [Module.Finite A (integralClosure A K)] :
    ∃ s ∉ p.asIdeal, ∀ b : integralClosure A K,
      ∃ a : A, algebraMap A (integralClosure A K) a = algebraMap A (integralClosure A K) s * b := by
  let B := integralClosure A K
  let N := (Algebra.linearMap A B).range
  let M := B ⧸ N
  have hquot (r : A) (b : B) :
      r • (Submodule.Quotient.mk b : M) = 0 ↔ ∃ a : A, algebraMap A B a = algebraMap A B r * b := by
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Algebra.smul_def]
    rfl
  have hsupp : p ∉ Module.support A M := by
    apply Module.notMem_support_iff'.mpr
    intro m
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective N m
    obtain ⟨z, hz⟩ := (isIntegrallyClosed_iff K).mp ‹IsIntegrallyClosed P›
      (show IsIntegral P (b : K) from b.2.tower_top)
    obtain ⟨⟨a, s⟩, hzs⟩ := IsLocalization.surj p.asIdeal.primeCompl z
    refine ⟨s, s.2, (hquot _ _).2 ⟨a, Subtype.ext ?_⟩⟩
    change algebraMap A K a = algebraMap A K (s : A) * (b : K)
    calc
      _ = algebraMap P K (algebraMap A P a) := IsScalarTower.algebraMap_apply A P K a
      _ = algebraMap P K (z * algebraMap A P (s : A)) := congrArg _ hzs.symm
      _ = _ := by rw [map_mul, ← IsScalarTower.algebraMap_apply A P K, hz, mul_comm]
  have hann : ¬ Module.annihilator A M ≤ p.asIdeal :=
    fun h ↦ hsupp (Module.mem_support_iff_of_finite.mpr h)
  obtain ⟨s, hs, hsp⟩ := Set.not_subset.mp hann
  exact ⟨s, hsp, fun b ↦ (hquot s b).1 (Module.mem_annihilator.mp hs _)⟩

section

variable {X : Scheme.{u}} [IsIntegral X]

/-- In an affine neighborhood of a normal point, some basic open neighborhood
has an invertible normalization map. -/
private theorem exists_basicOpen_isIso [IsFinite (fromNormalization X)]
    {U : X.Opens} (hU : IsAffineOpen U) {x : X} (hx : x ∈ U) (hn : X.IsNormalAt x) :
    ∃ s : Γ(X, U), x ∈ X.basicOpen s ∧ IsIso (fromNormalization X ∣_ X.basicOpen s) := by
  let ν := fromNormalization X
  let W := ν ⁻¹ᵁ U
  let A := Γ(X, U)
  let K := X.functionField
  let P := X.presheaf.stalk x
  let y : U := ⟨x, hx⟩
  let p := hU.primeIdealOf y
  let : Nonempty U := ⟨y⟩
  let B := integralClosure A K
  let := X.presheaf.algebra_section_stalk y
  let : IsLocalization.AtPrime P p.asIdeal := hU.isLocalization_stalk y
  let : IsScalarTower A P K := functionField_isScalarTower X U y
  let : IsIntegrallyClosed P := hn.2
  obtain ⟨e, he, _⟩ := affineSections X U hU
  have hmap (a : A) : e.hom (ν.app U a) = algebraMap A B a := congr($he a)
  have hfinite : (algebraMap A B).Finite := by
    have he' := congrArg CommRingCat.Hom.hom he
    change e.hom.hom.comp (ν.app U).hom = algebraMap A B at he'
    rw [← he']
    exact e.commRingCatIsoToRingEquiv.finite.comp (ν.finite_app U hU)
  let : Module.Finite A B := RingHom.finite_algebraMap.mp hfinite
  obtain ⟨s, hsp, hs⟩ := exists_common_denominator A P K p
  have hx' : x ∈ X.basicOpen s := (X.mem_basicOpen s x hx).2 (IsLocalization.map_units P
    (⟨s, hsp⟩ : p.asIdeal.primeCompl))
  refine ⟨s, hx', (isIso_morphismRestrict_iff_isIso_app ν (hU.basicOpen s)).2 ?_⟩
  have hW : IsAffineOpen W := hU.preimage ν
  let := hU.isLocalization_basicOpen s
  let := hW.isLocalization_basicOpen (ν.app U s)
  rw [hU.app_basicOpen_eq_away_map ν hW s]
  refine IsIso.comp_isIso' ((ConcreteCategory.isIso_iff_bijective _).2 ⟨?_, ?_⟩)
    ((normalization X).presheaf.map_isIso _)
  · apply (IsLocalization.Away.map_injective_iff _ (ν.app U).hom s).2
    intro a ha
    refine ⟨0, ?_⟩
    have hf : Function.Injective (ν.app U) := by
      intro a b hab
      apply X.germToFunctionField_injective U
      have eq : algebraMap A B a = algebraMap A B b := by rw [← hmap, ← hmap, hab]
      exact congrArg Subtype.val eq
    simpa using hf (show ν.app U a = ν.app U 0 by simpa using ha)
  · apply (IsLocalization.Away.map_surjective_iff _ _ (ν.app U).hom s).2
    intro b
    obtain ⟨a, ha⟩ := hs (e.hom b)
    refine ⟨a, 1, ?_⟩
    apply (ConcreteCategory.bijective_of_isIso e.hom).injective
    simpa only [CommRingCat.hom_ofHom, RingHom.coe_coe, pow_one, map_mul, hmap] using ha

/-- Every point in an open over which normalization is an isomorphism is normal. -/
private theorem normal_of_isIso_restrict (U : X.Opens) [IsIso (fromNormalization X ∣_ U)]
    {x : X} (hx : x ∈ U) : X.IsNormalAt x := by
  let ν := fromNormalization X
  obtain ⟨y, rfl⟩ := surjective_fromNormalization X x
  let z : ν ⁻¹ᵁ U := ⟨y, hx⟩
  have : IsIso (ν.stalkMap y) :=
    ((MorphismProperty.isomorphisms CommRingCat).arrow_mk_iso_iff
      (morphismRestrictStalkMap ν U z)).mp
        (((isIso_iff_isIso_stalkMap (ν ∣_ U)).mp
          (inferInstanceAs (IsIso (fromNormalization X ∣_ U)))).2 z)
  let : IsIntegrallyClosed ((normalization X).presheaf.stalk y) := (normal_normalization X y).2
  exact ⟨inferInstance, IsIntegrallyClosed.of_equiv
    (asIso (ν.stalkMap y)).symm.commRingCatIsoToRingEquiv⟩

end

variable (k : Type u) [Field k] (X : Scheme.{u}) [IsIntegral X]
  (f : X ⟶ Spec (CommRingCat.of k))
  [LocallyOfFiniteType f] [QuasiCompact f]

include f in
/-- The normal locus of an integral finite type scheme over a field is open. -/
theorem isOpen_normalLocus : IsOpen X.normalLocus := by
  let := finite_fromNormalization k X f
  refine isOpen_iff_forall_mem_open.mpr fun x hx ↦ ?_
  obtain ⟨_, ⟨U : X.Opens, hU, rfl⟩, hxU, _⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  obtain ⟨s, hxs, hs⟩ := exists_basicOpen_isIso hU hxU hx
  exact ⟨X.basicOpen s, fun _ hy ↦ normal_of_isIso_restrict _ hy, (X.basicOpen s).2, hxs⟩

/-- The generic stalk of an integral scheme is its function field. -/
theorem genericPoint_mem_normalLocus : genericPoint X ∈ X.normalLocus := by
  change IsDomain X.functionField ∧ IsIntegrallyClosed X.functionField
  exact ⟨inferInstance, inferInstance⟩

include f in
/-- The normalization is an isomorphism above the full normal locus. -/
theorem isIso_restrict_normalLocus (U : X.Opens) (hU : (U : Set X) = X.normalLocus) :
    IsIso (fromNormalization X ∣_ U) := by
  let := finite_fromNormalization k X f
  let ν := fromNormalization X
  apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict (P := .isomorphisms _) fun x ↦ ?_
  obtain ⟨_, ⟨V : X.Opens, hV, rfl⟩, hxV, hVU⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open x.2 U.2
  have hx : x.1 ∈ X.normalLocus := hU ▸ x.2
  obtain ⟨s, hxs, hs⟩ := exists_basicOpen_isIso hV hxV hx
  let W : U.toScheme.Opens := U.ι ⁻¹ᵁ X.basicOpen s
  have himage : U.ι ''ᵁ W = X.basicOpen s := by
    change U.ι ''ᵁ (U.ι ⁻¹ᵁ X.basicOpen s) = X.basicOpen s
    rw [U.ι.image_preimage_eq_opensRange_inf, U.opensRange_ι]
    exact inf_eq_right.mpr ((X.basicOpen_le s).trans hVU)
  refine ⟨W, hxs, ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff
    (morphismRestrictRestrict ν U W ≪≫ morphismRestrictEq ν himage)).mpr hs⟩

include f in
/-- The canonical normalization map induces an isomorphism of dense opens over X. -/
theorem birational_fromNormalization : Scheme.BirationalOver (fromNormalization X) (𝟙 X) := by
  let ν := fromNormalization X
  let U : X.Opens := ⟨X.normalLocus, isOpen_normalLocus k X f⟩
  let V := ν ⁻¹ᵁ U
  let := integral_normalization X
  have hη : genericPoint X ∈ U := genericPoint_mem_normalLocus X
  obtain ⟨y, hy⟩ := surjective_fromNormalization X (genericPoint X)
  have hyV : y ∈ V := by change ν y ∈ U; rwa [hy]
  let := isIso_restrict_normalLocus k X f U rfl
  refine ⟨⟨V, V.2.dense ⟨y, hyV⟩, U, U.2.dense ⟨_, hη⟩, asIso (ν ∣_ U)⟩, ?_⟩
  change (ν ∣_ U) ≫ U.ι ≫ 𝟙 X = V.ι ≫ ν
  rw [Category.comp_id]
  exact morphismRestrict_ι ν U

end SchemeFoundations.NormalizationOnNormalLocus
